module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.NatAntidiagonal
public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Grothendieck Gamma-Operations, Augmented Gamma-Filtrations, and Adams Polynomial Annihilation

This module develops Grothendieck's $\gamma$-operations $\gamma^n(x) = \lambda^n(x + n - 1)$ on
commutative rings with unital Cauchy $\lambda$-maps, constructs the canonical multiplicative
$\gamma$-filtration on augmented rings, proves Kratzer-Soule graded Adams eigenvalue propagation
and nilpotent polynomial annihilation $\prod_{j=0}^N (\psi^k - k^j \cdot \mathrm{id}) = 0$, and
constructs the projective-space model $R_N = \mathbb{Z}[T] / (T^{N+1})$ with sharpness witnesses.

## Main declarations

* `KTheory.SpecialLambda.FilteredGamma.sum_antidiagonal_choose_mul_choose`: dual Chu-Vandermonde
  convolution $\sum_{i+j=N} \binom{i}{a}\binom{j}{b} = \binom{N+1}{a+b+1}$.
* `KTheory.SpecialLambda.FilteredGamma.IsUnitalLambdaMap`, `IsLineElement`, `gammaOp`,
  `gammaOp_eq_sum_Icc`, `gammaOp_add`, `gammaSeries`: Cauchy $\lambda$-maps and $\gamma$-series.
* `KTheory.SpecialLambda.FilteredGamma.gammaOp_line_sub_one_of_two_le`,
  `gammaOp_sum_line_sub_one_eq_zero_of_gt`, `gammaOp_sum_line_sub_one_self`: line-sum Euler class.
* `KTheory.SpecialLambda.FilteredGamma.gammaFiltrationIdeal`, `AugmentedGammaFiltration`,
  `AugmentedGammaFiltration.psi_sub_pow_mem_succ_of_mul`: $\gamma$-filtrations and propagation.
* `KTheory.SpecialLambda.FilteredGamma.adamsAnnihilatorPoly`,
  `AugmentedGammaFiltration.prod_adams_sub_pow_eq_zero`: nilpotent Adams polynomial annihilation.
* `KTheory.SpecialLambda.FilteredGamma.ProjSpaceRing`, `projSpaceFiltration`, `polyFiltration`,
  `polyFiltration_adamsProdEnd_two_ne_zero`, `projSpace_adamsOmittedEnd_two_pow_ne_zero`:
  projective-space model $\mathbb{Z}[T]/(T^{N+1})$ and sharpness counterexamples.

## References

* A. Grothendieck, P. Berthelot, L. Illusie, *SGA 6*, Expose V, LNM 225, Springer, 1971.
* C. Kratzer, *$\lambda$-structure en $K$-theorie algebrique*, Comment. Math. Helv. 55 (1980),
  233-254, Sections 2-3, Proposition 2.5 and Theorem 3.1.
* C. Soule, *Operations en $K$-theorie algebrique*, Canad. J. Math. 37 (1985), 488-550, Section 1.3.
-/

public section

namespace PaperLib.KTheory.SpecialLambda.FilteredGamma

universe u

/-! ### Negative-binomial convolution and antidiagonal combinatorics -/

section Combinatorics

private lemma sum_range_choose_mul_choose (N a b : ℕ) :
    ∑ i ∈ Finset.range (N + 1), i.choose a * (N - i).choose b = (N + 1).choose (a + b + 1) := by
  induction N generalizing b with
  | zero =>
    rw [Finset.range_one, Finset.sum_singleton, Nat.zero_sub]
    rcases a with _ | a'
    · rcases b with _ | b'
      · simp
      · rw [Nat.choose_zero_right, Nat.choose_zero_succ, mul_zero,
          Nat.choose_eq_zero_of_lt (by omega : 0 + 1 < 0 + (b' + 1) + 1)]
    · rw [Nat.choose_zero_succ, zero_mul,
        Nat.choose_eq_zero_of_lt (by omega : 0 + 1 < a' + 1 + b + 1)]
  | succ N ih =>
    rcases b with _ | b'
    · rw [Finset.sum_range_succ]
      have ih0 := ih 0
      simp only [Nat.choose_zero_right, mul_one, add_zero] at ih0 ⊢
      rw [ih0, add_comm, ← Nat.choose_succ_succ (N + 1) a]
    · rw [Finset.sum_range_succ, Nat.sub_self, Nat.choose_zero_succ, mul_zero, add_zero]
      have hcongr : ∑ i ∈ Finset.range (N + 1), i.choose a * (N + 1 - i).choose (b' + 1) =
          ∑ i ∈ Finset.range (N + 1),
            (i.choose a * (N - i).choose b' + i.choose a * (N - i).choose (b' + 1)) :=
        Finset.sum_congr rfl fun i hi ↦ by
          have hi_lt := Finset.mem_range.mp hi
          rw [show N + 1 - i = (N - i) + 1 by omega, Nat.choose_succ_succ (N - i) b', mul_add]
      rw [hcongr, Finset.sum_add_distrib, ih b', ih (b' + 1),
        show a + (b' + 1) + 1 = (a + b' + 1) + 1 by omega,
        ← Nat.choose_succ_succ (N + 1) (a + b' + 1)]

/-- Dual Chu-Vandermonde convolution over `Finset.antidiagonal N`. -/
theorem sum_antidiagonal_choose_mul_choose (N a b : ℕ) :
    ∑ p ∈ Finset.antidiagonal N, p.1.choose a * p.2.choose b = (N + 1).choose (a + b + 1) := by
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ i.choose a * j.choose b) N]
  exact sum_range_choose_mul_choose N a b

private lemma sum_range_antidiagonal_choose_eq_product
    {R : Type u} [CommRing R] (N : ℕ) (g : ℕ → ℕ → R) :
    ∑ k ∈ Finset.range (N + 1),
      ∑ q ∈ Finset.antidiagonal k, ((N + 1).choose (k + 1) : R) * g q.1 q.2 =
    ∑ a ∈ Finset.range (N + 1),
      ∑ b ∈ Finset.range (N + 1), ((N + 1).choose (a + b + 1) : R) * g a b := by
  have hinner : ∀ k ∈ Finset.range (N + 1),
      ∑ q ∈ Finset.antidiagonal k, ((N + 1).choose (k + 1) : R) * g q.1 q.2 =
        ∑ q ∈ Finset.antidiagonal k, ((N + 1).choose (q.1 + q.2 + 1) : R) * g q.1 q.2 :=
    fun _ _ ↦ Finset.sum_congr rfl fun _ hq ↦ by rw [Finset.mem_antidiagonal.mp hq]
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range (N + 1)) : Set ℕ) Finset.antidiagonal :=
    fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun _ h1 h2 ↦
      hne ((Finset.mem_antidiagonal.mp h1).symm.trans (Finset.mem_antidiagonal.mp h2))
  rw [Finset.sum_congr rfl hinner, ← Finset.sum_biUnion hdisj, ← Finset.sum_product']
  refine Finset.sum_subset (fun q hq ↦ ?_) (fun q _ hq_not ↦ ?_)
  · rcases Finset.mem_biUnion.mp hq with ⟨k, hk, hqk⟩
    have hk_lt := Finset.mem_range.mp hk
    have hsum := Finset.mem_antidiagonal.mp hqk
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩
  · have hgt : N + 1 < q.1 + q.2 + 1 := by
      by_contra hnot
      exact hq_not (Finset.mem_biUnion.mpr
        ⟨q.1 + q.2, Finset.mem_range.mpr (by omega), Finset.mem_antidiagonal.mpr rfl⟩)
    rw [Nat.choose_eq_zero_of_lt hgt, Nat.cast_zero, zero_mul]

end Combinatorics

/-! ### Unital Cauchy lambda-operations, line elements, and Grothendieck gamma-operations -/

section GammaOperations

variable {R : Type u} [CommRing R]

/-- A unital Cauchy $\lambda$-map `lam : ℕ → R → R` on `R` satisfies $\lambda^0 = 1$,
$\lambda^1 = \mathrm{id}$, Cauchy additivity, and $\lambda^k(1) = 0$ for $k \ge 2$. -/
structure IsUnitalLambdaMap (lam : ℕ → R → R) : Prop where
  /-- The zeroth operation is identically `1`. -/
  map_zero : ∀ x : R, lam 0 x = 1
  /-- The first operation is the identity map. -/
  map_one : ∀ x : R, lam 1 x = x
  /-- Exponential Cauchy additivity on sums in `R`. -/
  map_add : ∀ (n : ℕ) (x y : R),
    lam n (x + y) = ∑ p ∈ Finset.antidiagonal n, lam p.1 x * lam p.2 y
  /-- Higher exterior powers of `1 : R` vanish for `k ≥ 2`. -/
  map_one_elem_of_two_le : ∀ ⦃k : ℕ⦄, 2 ≤ k → lam k 1 = 0

/-- An element `ℓ : R` is a line element if `lam 1 ℓ = ℓ` and `lam k ℓ = 0` for `k ≥ 2`. -/
structure IsLineElement (lam : ℕ → R → R) (ℓ : R) : Prop where
  /-- The first exterior power fixes `ℓ`. -/
  map_one : lam 1 ℓ = ℓ
  /-- All exterior powers of degree at least `2` vanish on `ℓ`. -/
  map_of_two_le : ∀ ⦃k : ℕ⦄, 2 ≤ k → lam k ℓ = 0

/-- Under a unital Cauchy $\lambda$-map, `1 : R` is a line element. -/
theorem IsUnitalLambdaMap.isLineElement_one {lam : ℕ → R → R} (h : IsUnitalLambdaMap lam) :
    IsLineElement lam (1 : R) :=
  ⟨h.map_one 1, h.map_one_elem_of_two_le⟩

/-- Every positive exterior power `lam k 0` (`k ≥ 1`) vanishes automatically. -/
theorem IsUnitalLambdaMap.map_zero_elem_of_pos {lam : ℕ → R → R} (h : IsUnitalLambdaMap lam)
    {k : ℕ} (hk : 0 < k) : lam k (0 : R) = 0 := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 => omega
    | 1 => exact h.map_one 0
    | n + 2 =>
      have hsum := h.map_add (n + 2) (0 : R) 0
      rw [zero_add, Finset.Nat.antidiagonal_succ_succ', Finset.sum_cons, Finset.sum_cons,
        Finset.sum_map] at hsum
      change lam (n + 2) (0 : R) = lam 0 (0 : R) * lam (n + 2) (0 : R) +
        (lam (n + 2) (0 : R) * lam 0 (0 : R) +
          ∑ p ∈ Finset.antidiagonal n, lam (p.1 + 1) (0 : R) * lam (p.2 + 1) (0 : R)) at hsum
      have hmid : ∑ p ∈ Finset.antidiagonal n, lam (p.1 + 1) (0 : R) * lam (p.2 + 1) (0 : R) = 0 :=
        Finset.sum_eq_zero fun p hp ↦ by
          have hp_eq := Finset.mem_antidiagonal.mp hp
          rw [ih (p.1 + 1) (by omega) (Nat.succ_pos p.1), zero_mul]
      rw [hmid, add_zero, h.map_zero, one_mul, mul_one] at hsum
      have h0 : lam (n + 2) (0 : R) =
          (lam (n + 2) (0 : R) + lam (n + 2) (0 : R)) - lam (n + 2) (0 : R) := by ring
      rwa [← hsum, sub_self] at h0

/-- On natural-number multiples `(m : R)` of `1`, `lam k (m : R) = (m.choose k : R)`. -/
theorem IsUnitalLambdaMap.map_natCast {lam : ℕ → R → R} (h : IsUnitalLambdaMap lam)
    (k m : ℕ) : lam k (m : R) = (m.choose k : R) := by
  induction m generalizing k with
  | zero =>
    rcases k with _ | k'
    · simp [h.map_zero]
    · simp [h.map_zero_elem_of_pos (Nat.succ_pos k')]
  | succ m ih =>
    rcases k with _ | _ | k''
    · simp [h.map_zero]
    · rw [Nat.cast_succ, h.map_add 1 (m : R) 1, Finset.Nat.sum_antidiagonal_succ',
        Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
      simp [ih, h.map_zero, h.map_one]
    · rw [Nat.cast_succ, h.map_add (k'' + 2) (m : R) 1, Finset.Nat.sum_antidiagonal_succ',
        Finset.Nat.sum_antidiagonal_succ']
      have htail :
          ∑ p ∈ Finset.antidiagonal k'', lam p.1 (m : R) * lam (p.2 + 1 + 1) (1 : R) = 0 :=
        Finset.sum_eq_zero fun p _ ↦ by
          rw [h.map_one_elem_of_two_le (by omega : 2 ≤ p.2 + 1 + 1), mul_zero]
      rw [htail, add_zero, h.map_zero, h.map_one, mul_one, mul_one, ih (k'' + 2), ih (k'' + 1),
        Nat.choose_succ_succ m (k'' + 1), Nat.cast_add, add_comm]

/-- Grothendieck's $\gamma$-operation $\gamma^n(x) = \lambda^n(x + n - 1)$ ($\gamma^0(x) = 1$). -/
def gammaOp (lam : ℕ → R → R) (n : ℕ) (x : R) : R :=
  if n = 0 then 1 else lam n (x + (n - 1 : ℕ))

/-- Zeroth Grothendieck $\gamma$-operation is identically `1`. -/
@[simp] theorem gammaOp_zero (lam : ℕ → R → R) (x : R) : gammaOp lam 0 x = 1 := by rfl

/-- Successor formula `gammaOp lam (n + 1) x = lam (n + 1) (x + n)` without subtraction. -/
theorem gammaOp_succ (lam : ℕ → R → R) (n : ℕ) (x : R) :
    gammaOp lam (n + 1) x = lam (n + 1) (x + (n : R)) := by simp [gammaOp]

/-- First Grothendieck $\gamma$-operation agrees with the identity map when `lam 1 = id`. -/
@[simp] theorem gammaOp_one {lam : ℕ → R → R} (h : IsUnitalLambdaMap lam) (x : R) :
    gammaOp lam 1 x = x := by rw [gammaOp_succ, Nat.cast_zero, add_zero, h.map_one]

/-- Every positive $\gamma$-operation vanishes at `0 : R`. -/
@[simp] theorem gammaOp_zero_elem_of_pos {lam : ℕ → R → R} (h : IsUnitalLambdaMap lam)
    {n : ℕ} (hn : 0 < n) : gammaOp lam n (0 : R) = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.sub_add_cancel hn).symm⟩
  rw [gammaOp_succ, zero_add, h.map_natCast, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self m),
    Nat.cast_zero]

/-- Range-indexed binomial expansion $\gamma^{n+1}(x) = \sum_{a=0}^M \binom{n}{a} \lambda^{a+1}(x)$
for $M \ge n$. -/
theorem gammaOp_succ_eq_sum_range {lam : ℕ → R → R} (h : IsUnitalLambdaMap lam)
    {n M : ℕ} (hnM : n ≤ M) (x : R) :
    gammaOp lam (n + 1) x = ∑ a ∈ Finset.range (M + 1), (n.choose a : R) * lam (a + 1) x := by
  have hzero : lam (n + 1) (n : R) = 0 := by
    rw [h.map_natCast, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self n), Nat.cast_zero]
  have hself : gammaOp lam (n + 1) x =
      ∑ a ∈ Finset.range (n + 1), (n.choose a : R) * lam (a + 1) x := by
    rw [gammaOp_succ, h.map_add, Finset.Nat.sum_antidiagonal_succ, hzero, mul_zero, zero_add]
    change ∑ p ∈ Finset.antidiagonal n, lam (p.1 + 1) x * lam p.2 (n : R) = _
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b ↦ lam (a + 1) x * lam b (n : R)) n]
    exact Finset.sum_congr rfl fun a ha ↦ by
      rw [h.map_natCast, Nat.choose_symm (Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)), mul_comm]
  rw [hself]
  refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hnM)) fun a _ ha_not ↦ ?_
  have hnot := Finset.mem_range.not.mp ha_not
  rw [Nat.choose_eq_zero_of_lt (by omega : n < a), Nat.cast_zero, zero_mul]

/-- Binomial transition $\gamma^n(x) = \sum_{k=1}^n \binom{n-1}{k-1} \lambda^k(x)$ for $n \ge 1$. -/
theorem gammaOp_eq_sum_Icc {lam : ℕ → R → R} (h : IsUnitalLambdaMap lam)
    {n : ℕ} (hn : 1 ≤ n) (x : R) :
    gammaOp lam n x = ∑ k ∈ Finset.Icc 1 n, ((n - 1).choose (k - 1) : R) * lam k x := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.sub_add_cancel hn).symm⟩
  have hIcc : Finset.Icc 1 (m + 1) = (Finset.range (m + 1)).map ⟨Nat.succ, Nat.succ_injective⟩ := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
    exact ⟨fun hk ↦ ⟨k - 1, by omega, by omega⟩, fun ⟨a, ha, hka⟩ ↦ by omega⟩
  rw [gammaOp_succ_eq_sum_range h (le_refl m) x, hIcc, Finset.sum_map]
  rfl

/-- Exponential Cauchy additivity $\gamma^n(x + y) = \sum_{i + j = n} \gamma^i(x)\gamma^j(y)$ for
Grothendieck's $\gamma$-operations. -/
theorem gammaOp_add {lam : ℕ → R → R} (h : IsUnitalLambdaMap lam) (n : ℕ) (x y : R) :
    gammaOp lam n (x + y) = ∑ p ∈ Finset.antidiagonal n, gammaOp lam p.1 x * gammaOp lam p.2 y := by
  match n with
  | 0 => simp
  | 1 =>
    rw [Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
    simp [gammaOp_one h, add_comm]
  | N + 2 =>
    rw [Finset.Nat.antidiagonal_succ_succ', Finset.sum_cons, Finset.sum_cons, Finset.sum_map]
    change gammaOp lam (N + 2) (x + y) = gammaOp lam 0 x * gammaOp lam (N + 2) y +
      (gammaOp lam (N + 2) x * gammaOp lam 0 y +
        ∑ p ∈ Finset.antidiagonal N, gammaOp lam (p.1 + 1) x * gammaOp lam (p.2 + 1) y)
    rw [gammaOp_zero, gammaOp_zero, one_mul, mul_one]
    have hmid : ∑ p ∈ Finset.antidiagonal N, gammaOp lam (p.1 + 1) x * gammaOp lam (p.2 + 1) y =
        ∑ a ∈ Finset.range (N + 1), ∑ b ∈ Finset.range (N + 1),
          ((N + 1).choose (a + b + 1) : R) * (lam (a + 1) x * lam (b + 1) y) := by
      have hexpand : ∀ p ∈ Finset.antidiagonal N,
          gammaOp lam (p.1 + 1) x * gammaOp lam (p.2 + 1) y =
            ∑ a ∈ Finset.range (N + 1), ∑ b ∈ Finset.range (N + 1),
              ((p.1.choose a * p.2.choose b : ℕ) : R) * (lam (a + 1) x * lam (b + 1) y) := by
        intro p hp
        have hp_eq := Finset.mem_antidiagonal.mp hp
        rw [gammaOp_succ_eq_sum_range h (by omega : p.1 ≤ N) x,
          gammaOp_succ_eq_sum_range h (by omega : p.2 ≤ N) y, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
        push_cast
        ring
      rw [Finset.sum_congr rfl hexpand, Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [← Finset.sum_mul, ← Nat.cast_sum, sum_antidiagonal_choose_mul_choose N a b]
    rw [hmid, gammaOp_succ_eq_sum_range h (le_refl (N + 1)) (x + y), Finset.sum_range_succ']
    have hterm0 : ((N + 1).choose 0 : R) * lam 1 (x + y) =
        ((N + 1).choose 0 : R) * lam 1 y + ((N + 1).choose 0 : R) * lam 1 x := by
      rw [h.map_one, h.map_one, h.map_one]
      ring
    have hsplit : ∀ k ∈ Finset.range (N + 1), ((N + 1).choose (k + 1) : R) * lam (k + 2) (x + y) =
        ((N + 1).choose (k + 1) : R) * lam (k + 2) y +
          (((N + 1).choose (k + 1) : R) * lam (k + 2) x + ∑ q ∈ Finset.antidiagonal k,
            ((N + 1).choose (k + 1) : R) * (lam (q.1 + 1) x * lam (q.2 + 1) y)) := by
      intro k _
      rw [h.map_add (k + 2) x y, Finset.Nat.antidiagonal_succ_succ', Finset.sum_cons,
        Finset.sum_cons, Finset.sum_map]
      change ((N + 1).choose (k + 1) : R) * (lam 0 x * lam (k + 2) y +
        (lam (k + 2) x * lam 0 y +
          ∑ q ∈ Finset.antidiagonal k, lam (q.1 + 1) x * lam (q.2 + 1) y)) = _
      rw [h.map_zero, h.map_zero, one_mul, mul_one, mul_add, mul_add, Finset.mul_sum]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_add_distrib, hterm0,
      sum_range_antidiagonal_choose_eq_product N (fun a b ↦ lam (a + 1) x * lam (b + 1) y)]
    have hy : gammaOp lam (N + 2) y =
        (∑ k ∈ Finset.range (N + 1), ((N + 1).choose (k + 1) : R) * lam (k + 2) y) +
          ((N + 1).choose 0 : R) * lam 1 y := by
      rw [gammaOp_succ_eq_sum_range h (le_refl (N + 1)) y, Finset.sum_range_succ']
    have hx : gammaOp lam (N + 2) x =
        (∑ k ∈ Finset.range (N + 1), ((N + 1).choose (k + 1) : R) * lam (k + 2) x) +
          ((N + 1).choose 0 : R) * lam 1 x := by
      rw [gammaOp_succ_eq_sum_range h (le_refl (N + 1)) x, Finset.sum_range_succ']
    rw [hy, hx]
    ring

/-- Formal power series $\gamma_t(x) = \sum_{n \ge 0} \gamma^n(x) t^n$. -/
noncomputable def gammaSeries (lam : ℕ → R → R) (x : R) : PowerSeries R :=
  PowerSeries.mk fun n ↦ gammaOp lam n x

/-- Coefficient `n` of `gammaSeries lam x` is `gammaOp lam n x`. -/
@[simp] theorem coeff_gammaSeries (lam : ℕ → R → R) (n : ℕ) (x : R) :
    PowerSeries.coeff n (gammaSeries lam x) = gammaOp lam n x :=
  PowerSeries.coeff_mk n _

/-- Exponential law $\gamma_t(x + y) = \gamma_t(x) \cdot \gamma_t(y)$. -/
theorem gammaSeries_add {lam : ℕ → R → R} (h : IsUnitalLambdaMap lam) (x y : R) :
    gammaSeries lam (x + y) = gammaSeries lam x * gammaSeries lam y := by
  ext n
  rw [coeff_gammaSeries, PowerSeries.coeff_mul, gammaOp_add h]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [coeff_gammaSeries, coeff_gammaSeries]

/-- At `0 : R`, `gammaSeries lam 0 = 1`. -/
@[simp] theorem gammaSeries_zero {lam : ℕ → R → R} (h : IsUnitalLambdaMap lam) :
    gammaSeries lam (0 : R) = 1 := by
  ext (_ | k)
  · simp
  · simp [gammaOp_zero_elem_of_pos h (Nat.succ_pos k)]

/-- Multiplicative inversion $\gamma_t(x) \cdot \gamma_t(-x) = 1$ in $R\llbracket t\rrbracket$. -/
theorem gammaSeries_mul_neg {lam : ℕ → R → R} (h : IsUnitalLambdaMap lam) (x : R) :
    gammaSeries lam x * gammaSeries lam (-x) = 1 := by
  rw [← gammaSeries_add h x (-x), add_neg_cancel, gammaSeries_zero h]

/-! ### Rank-zero line differences and finite sums of line elements -/

/-- Under a unital Cauchy $\lambda$-map, $\gamma^1(\ell - 1) = \ell - 1$. -/
theorem gammaOp_line_sub_one_one {lam : ℕ → R → R} (h : IsUnitalLambdaMap lam) (ℓ : R) :
    gammaOp lam 1 (ℓ - 1) = ℓ - 1 :=
  gammaOp_one h (ℓ - 1)

/-- Rank-zero line difference vanishing: if $\ell \in R$ is a line element, then
$\gamma^n(\ell - 1) = 0$ for all $n \ge 2$. -/
theorem gammaOp_line_sub_one_of_two_le {lam : ℕ → R → R} (h : IsUnitalLambdaMap lam)
    {ℓ : R} (hℓ : IsLineElement lam ℓ) {n : ℕ} (hn : 2 ≤ n) :
    gammaOp lam n (ℓ - 1) = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, (Nat.sub_add_cancel hn).symm⟩
  have harg : (ℓ - 1) + ((m + 1 : ℕ) : R) = ℓ + (m : R) := by
    push_cast
    ring
  rw [gammaOp_succ, harg, h.map_add]
  refine Finset.sum_eq_zero fun p hp ↦ ?_
  have hp_eq := Finset.mem_antidiagonal.mp hp
  by_cases hp2 : 2 ≤ p.1
  · rw [hℓ.map_of_two_le hp2, zero_mul]
  · rw [h.map_natCast, Nat.choose_eq_zero_of_lt (by omega : m < p.2), Nat.cast_zero, mul_zero]

/-- Pascal recurrence $\gamma^{n+1}(x + (\ell - 1)) = \gamma^{n+1}(x) + \gamma^n(x) (\ell - 1)$
for a line element $\ell$. -/
theorem gammaOp_add_line_sub_one_succ {lam : ℕ → R → R} (h : IsUnitalLambdaMap lam)
    {ℓ : R} (hℓ : IsLineElement lam ℓ) (n : ℕ) (x : R) :
    gammaOp lam (n + 1) (x + (ℓ - 1)) = gammaOp lam (n + 1) x + gammaOp lam n x * (ℓ - 1) := by
  rw [gammaOp_add h (n + 1) x (ℓ - 1), Finset.Nat.sum_antidiagonal_succ']
  rcases n with _ | m
  · rw [Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
    simp [gammaOp_line_sub_one_one h]
  · rw [Finset.Nat.sum_antidiagonal_succ']
    have htail : ∑ p ∈ Finset.antidiagonal m,
        gammaOp lam p.1 x * gammaOp lam (p.2 + 1 + 1) (ℓ - 1) = 0 :=
      Finset.sum_eq_zero fun p _ ↦ by
        rw [gammaOp_line_sub_one_of_two_le h hℓ (by omega : 2 ≤ p.2 + 1 + 1), mul_zero]
    rw [htail, add_zero, gammaOp_zero, mul_one, gammaOp_line_sub_one_one h]

/-- Finite $\gamma$-dimension of sums of rank-zero line differences: for $r$ line elements
$\ell_0, \dots, \ell_{r-1} \in R$, $\gamma^n(\sum_{i < r} (\ell_i - 1)) = 0$ for every $n > r$. -/
theorem gammaOp_sum_line_sub_one_eq_zero_of_gt {lam : ℕ → R → R} (h : IsUnitalLambdaMap lam)
    {r : ℕ} (f : Fin r → R) (hf : ∀ i, IsLineElement lam (f i)) {n : ℕ} (hn : r < n) :
    gammaOp lam n (∑ i : Fin r, (f i - 1)) = 0 := by
  induction r generalizing n with
  | zero =>
    rw [Finset.univ_eq_empty, Finset.sum_empty]
    exact gammaOp_zero_elem_of_pos h (by omega)
  | succ r ih =>
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.sub_add_cancel (by omega : 1 ≤ n)).symm⟩
    rw [Fin.sum_univ_castSucc, gammaOp_add_line_sub_one_succ h (hf (Fin.last r)) m,
      ih (fun i ↦ f (Fin.castSucc i)) (fun i ↦ hf (Fin.castSucc i)) (by omega : r < m + 1),
      ih (fun i ↦ f (Fin.castSucc i)) (fun i ↦ hf (Fin.castSucc i)) (by omega : r < m),
      zero_mul, add_zero]

/-- Top Euler product formula $\gamma^r(\sum_{i < r} (\ell_i - 1)) = \prod_{i < r} (\ell_i - 1)$. -/
theorem gammaOp_sum_line_sub_one_self {lam : ℕ → R → R} (h : IsUnitalLambdaMap lam)
    {r : ℕ} (f : Fin r → R) (hf : ∀ i, IsLineElement lam (f i)) :
    gammaOp lam r (∑ i : Fin r, (f i - 1)) = ∏ i : Fin r, (f i - 1) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Fin.sum_univ_castSucc, Fin.prod_univ_castSucc,
      gammaOp_add_line_sub_one_succ h (hf (Fin.last r)) r,
      gammaOp_sum_line_sub_one_eq_zero_of_gt h (fun i ↦ f (Fin.castSucc i))
        (fun i ↦ hf (Fin.castSucc i)) (Nat.lt_succ_self r),
      zero_add, ih (fun i ↦ f (Fin.castSucc i)) (fun i ↦ hf (Fin.castSucc i))]

end GammaOperations

/-! ### Canonical Grothendieck $\gamma$-filtration ideals on augmented rings -/

section CanonicalGammaFiltration

variable {R : Type u} [CommRing R]

/-- Set of $\gamma$-monomials $\gamma^{r_1}(u_1) \cdots \gamma^{r_s}(u_s)$ of weight
$r_1 + \dots + r_s \ge n$ with $u_i \in \ker(\varepsilon)$ and $r_i \ge 1$. -/
def gammaMonomialSet (eps : R →+* ℤ) (lam : ℕ → R → R) (n : ℕ) : Set R :=
  {z : R | ∃ l : List (ℕ × R), (∀ p ∈ l, 1 ≤ p.1 ∧ p.2 ∈ RingHom.ker eps) ∧
    n ≤ (l.map Prod.fst).sum ∧ (l.map fun p ↦ gammaOp lam p.1 p.2).prod = z}

/-- Grothendieck's canonical $\gamma$-filtration ideal $F^n_\gamma R \subseteq R$. -/
def gammaFiltrationIdeal (eps : R →+* ℤ) (lam : ℕ → R → R) (n : ℕ) : Ideal R :=
  Ideal.span (gammaMonomialSet eps lam n)

/-- Zeroth canonical $\gamma$-filtration ideal is $\top$. -/
@[simp] theorem gammaFiltrationIdeal_zero (eps : R →+* ℤ) (lam : ℕ → R → R) :
    gammaFiltrationIdeal eps lam 0 = ⊤ := by
  rw [Ideal.eq_top_iff_one]
  exact Ideal.subset_span ⟨[], by simp, by simp, by simp⟩

/-- Every $\gamma^r(u)$ with $r \ge 1$ and $u \in \ker(\varepsilon)$ lies in $F^r_\gamma R$. -/
theorem gammaOp_mem_gammaFiltrationIdeal {eps : R →+* ℤ} (lam : ℕ → R → R)
    {r : ℕ} (hr : 1 ≤ r) {u : R} (hu : u ∈ RingHom.ker eps) :
    gammaOp lam r u ∈ gammaFiltrationIdeal eps lam r := by
  refine Ideal.subset_span ⟨[(r, u)], fun p hp ↦ ?_, by simp, by simp⟩
  rcases List.mem_singleton.mp hp with rfl
  exact ⟨hr, hu⟩

/-- Antitonicity $m \le n \implies F^n_\gamma R \le F^m_\gamma R$. -/
theorem antitone_gammaFiltrationIdeal (eps : R →+* ℤ) (lam : ℕ → R → R) :
    Antitone (gammaFiltrationIdeal eps lam) :=
  fun _ _ hmn ↦ Ideal.span_mono fun _ ⟨l, hl, hsum, hprod⟩ ↦ ⟨l, hl, le_trans hmn hsum, hprod⟩

/-- Multiplicativity $F^i_\gamma R \cdot F^j_\gamma R \le F^{i + j}_\gamma R$. -/
theorem mul_gammaFiltrationIdeal_le (eps : R →+* ℤ) (lam : ℕ → R → R) (i j : ℕ) :
    gammaFiltrationIdeal eps lam i * gammaFiltrationIdeal eps lam j ≤
      gammaFiltrationIdeal eps lam (i + j) := by
  rw [gammaFiltrationIdeal, gammaFiltrationIdeal, gammaFiltrationIdeal, Ideal.span_mul_span]
  refine Ideal.span_mono ?_
  rintro z ⟨x, ⟨l₁, hl₁, hsum₁, rfl⟩, y, ⟨l₂, hl₂, hsum₂, rfl⟩, rfl⟩
  refine ⟨l₁ ++ l₂, fun p hp ↦ (List.mem_append.mp hp).elim (hl₁ p) (hl₂ p), ?_,
    by rw [List.map_append, List.prod_append]⟩
  rw [List.map_append, List.sum_append]
  exact add_le_add hsum₁ hsum₂

/-- First canonical $\gamma$-filtration step equals $\ker(\varepsilon)$. -/
theorem gammaFiltrationIdeal_one_eq_ker {eps : R →+* ℤ} {lam : ℕ → R → R}
    (h : IsUnitalLambdaMap lam)
    (hker : ∀ ⦃r : ℕ⦄, 1 ≤ r → ∀ ⦃u : R⦄, u ∈ RingHom.ker eps →
      gammaOp lam r u ∈ RingHom.ker eps) :
    gammaFiltrationIdeal eps lam 1 = RingHom.ker eps := by
  refine le_antisymm (Ideal.span_le.mpr ?_) fun u hu ↦ ?_
  · rintro z ⟨l, hl, hsum, rfl⟩
    match l with
    | [] => simp at hsum
    | p :: ps =>
      rw [List.map_cons, List.prod_cons]
      exact Ideal.mul_mem_right _ (RingHom.ker eps)
        (hker (hl p List.mem_cons_self).1 (hl p List.mem_cons_self).2)
  · have hmem := gammaOp_mem_gammaFiltrationIdeal lam (le_refl 1) hu
    rwa [gammaOp_one h] at hmem

end CanonicalGammaFiltration

/-! ### Augmented $\gamma$-filtrations and Kratzer-Soule graded eigenvalue propagation -/

section AugmentedFiltration

variable {R : Type u} [CommRing R]

/-- Multiplicative propagation of graded Adams eigenvalues along a descending multiplicative ideal
filtration `F : ℕ → Ideal R`. -/
theorem endomorphism_sub_nsmul_mem_succ_of_mul
    {F : ℕ → Ideal R} (hant : Antitone F) (hmul : ∀ i j, F i * F j ≤ F (i + j))
    (f : R →+* R) {i j a b : ℕ} {x y : R} (hx : x ∈ F i) (hy : y ∈ F j)
    (hfx : f x - a • x ∈ F (i + 1)) (hfy : f y - b • y ∈ F (j + 1)) :
    x * y ∈ F (i + j) ∧ f (x * y) - (a * b) • (x * y) ∈ F (i + j + 1) := by
  refine ⟨hmul i j (Ideal.mul_mem_mul hx hy), ?_⟩
  have hfy_mem_j : f y ∈ F j := by
    have hsum_j := (F j).add_mem (hant (Nat.le_succ j) hfy) ((F j).nsmul_mem hy b)
    rwa [sub_add_cancel] at hsum_j
  have hterm1 : (f x - a • x) * f y ∈ F (i + j + 1) :=
    (by omega : i + 1 + j = i + j + 1) ▸ hmul (i + 1) j (Ideal.mul_mem_mul hfx hfy_mem_j)
  have hterm2 : (a • x) * (f y - b • y) ∈ F (i + j + 1) :=
    (by omega : i + (j + 1) = i + j + 1) ▸
      hmul i (j + 1) (Ideal.mul_mem_mul ((F i).nsmul_mem hx a) hfy)
  have hid : (f x - a • x) * f y + (a • x) * (f y - b • y) = f (x * y) - (a * b) • (x * y) := by
    rw [map_mul, nsmul_eq_mul, nsmul_eq_mul, nsmul_eq_mul, Nat.cast_mul]
    ring
  exact hid ▸ (F (i + j + 1)).add_mem hterm1 hterm2

/-- Generator-to-ideal Kratzer-Soule propagation on `gammaFiltrationIdeal`. -/
theorem gammaFiltrationIdeal_psi_sub_pow_mem {eps : R →+* ℤ} {lam : ℕ → R → R}
    (hF1 : gammaFiltrationIdeal eps lam 1 = RingHom.ker eps)
    (f : R →+* R) (heps : eps.comp f = eps) (k n : ℕ)
    (hgen : ∀ ⦃r : ℕ⦄, 1 ≤ r → ∀ ⦃u : R⦄, u ∈ RingHom.ker eps →
      f (gammaOp lam r u) - (k ^ r : ℕ) • gammaOp lam r u ∈
        gammaFiltrationIdeal eps lam (r + 1))
    {z : R} (hz : z ∈ gammaFiltrationIdeal eps lam n) :
    f z - (k ^ n : ℕ) • z ∈ gammaFiltrationIdeal eps lam (n + 1) := by
  let F := gammaFiltrationIdeal eps lam
  have hant : Antitone F := antitone_gammaFiltrationIdeal eps lam
  have hmul : ∀ i j, F i * F j ≤ F (i + j) := mul_gammaFiltrationIdeal_le eps lam
  have hlist : ∀ l : List (ℕ × R), (∀ p ∈ l, 1 ≤ p.1 ∧ p.2 ∈ RingHom.ker eps) →
      (l.map fun p ↦ gammaOp lam p.1 p.2).prod ∈ F (l.map Prod.fst).sum ∧
        f (l.map fun p ↦ gammaOp lam p.1 p.2).prod -
          (k ^ (l.map Prod.fst).sum : ℕ) • (l.map fun p ↦ gammaOp lam p.1 p.2).prod ∈
            F ((l.map Prod.fst).sum + 1) := fun l hl ↦ by
    induction l with
    | nil =>
      simp only [List.map_nil, List.prod_nil, List.sum_nil, pow_zero, one_smul, map_one, sub_self]
      exact ⟨by simp [F], Ideal.zero_mem _⟩
    | cons p ps ih =>
      have hp := hl p List.mem_cons_self
      obtain ⟨hprod_mem, hprod_f⟩ := ih fun q hq ↦ hl q (List.mem_cons_of_mem p hq)
      obtain ⟨hstep_mem, hstep_f⟩ := endomorphism_sub_nsmul_mem_succ_of_mul hant hmul f
        (gammaOp_mem_gammaFiltrationIdeal lam hp.1 hp.2) hprod_mem (hgen hp.1 hp.2) hprod_f
      rw [← pow_add k p.1 (ps.map Prod.fst).sum] at hstep_f
      simpa only [List.map_cons, List.prod_cons, List.sum_cons] using And.intro hstep_mem hstep_f
  have hmon : ∀ m ∈ gammaMonomialSet eps lam n, m ∈ F n ∧ f m - (k ^ n : ℕ) • m ∈ F (n + 1) := by
    rintro m ⟨l, hl, hsum, rfl⟩
    obtain ⟨hm_W, hf_W⟩ := hlist l hl
    refine ⟨hant hsum hm_W, ?_⟩
    rcases eq_or_lt_of_le hsum with hEq | hlt
    · rwa [← hEq] at hf_W
    · have hm_succ := hant hlt hm_W
      have hs := (F (n + 1)).add_mem (hant (le_trans hlt (Nat.le_succ _)) hf_W)
        ((F (n + 1)).nsmul_mem hm_succ (k ^ (l.map Prod.fst).sum))
      rw [sub_add_cancel] at hs
      exact (F (n + 1)).sub_mem hs ((F (n + 1)).nsmul_mem hm_succ (k ^ n))
  refine (Submodule.span_induction (p := fun x _ ↦ x ∈ F n ∧ f x - (k ^ n : ℕ) • x ∈ F (n + 1))
    (fun x hx ↦ hmon x hx) (by simp) ?_ ?_ hz).2
  · intro x y _ _ hx hy
    have heq : f (x + y) - (k ^ n : ℕ) • (x + y) =
        (f x - (k ^ n : ℕ) • x) + (f y - (k ^ n : ℕ) • y) := by
      rw [map_add, smul_add]
      abel
    exact ⟨(F n).add_mem hx.1 hy.1, heq ▸ (F (n + 1)).add_mem hx.2 hy.2⟩
  · intro r x _ hx
    have hfr_sub : f r - r ∈ F 1 := by
      change f r - r ∈ gammaFiltrationIdeal eps lam 1
      have hcomp : eps (f r) = eps r := RingHom.congr_fun heps r
      rw [hF1, RingHom.mem_ker, map_sub, hcomp, sub_self]
    have hfx_n : f x ∈ F n := by
      have hsum_n := (F n).add_mem (hant (Nat.le_succ n) hx.2) ((F n).nsmul_mem hx.1 (k ^ n))
      rwa [sub_add_cancel] at hsum_n
    have hid : f (r • x) - (k ^ n : ℕ) • (r • x) =
        (f r - r) * f x + r * (f x - (k ^ n : ℕ) • x) := by
      rw [smul_eq_mul, map_mul, nsmul_eq_mul, nsmul_eq_mul]
      ring
    exact ⟨Ideal.mul_mem_left (F n) r hx.1, hid ▸ (F (n + 1)).add_mem
      ((Nat.add_comm 1 n) ▸ hmul 1 n (Ideal.mul_mem_mul hfr_sub hfx_n))
      (Ideal.mul_mem_left _ r hx.2)⟩

end AugmentedFiltration

/-- An augmented $\gamma$-filtration on `R` consists of `eps : R →+* ℤ`, a descending
multiplicative filtration `fil : ℕ → Ideal R`, and Adams endomorphisms `psi : ℕ → (R →+* R)`. -/
structure AugmentedGammaFiltration (R : Type u) [CommRing R] where
  /-- Virtual-rank augmentation homomorphism `ε : R →+* ℤ`. -/
  eps : R →+* ℤ
  /-- Descending ideal filtration `F^j R`. -/
  fil : ℕ → Ideal R
  /-- Zeroth filtration step is the whole ring `⊤`. -/
  fil_zero : fil 0 = ⊤
  /-- First filtration step is the augmentation ideal `ker ε`. -/
  fil_one : fil 1 = RingHom.ker eps
  /-- Descending order relation `i ≤ j → fil j ≤ fil i`. -/
  fil_antitone : ∀ ⦃i j : ℕ⦄, i ≤ j → fil j ≤ fil i
  /-- Multiplicativity `fil i * fil j ≤ fil (i + j)`. -/
  mul_fil_le : ∀ i j : ℕ, fil i * fil j ≤ fil (i + j)
  /-- Family of Adams ring endomorphisms `ψ^k : R →+* R`. -/
  psi : ℕ → (R →+* R)
  /-- First Adams operation is the identity endomorphism. -/
  psi_one : psi 1 = RingHom.id R
  /-- Semigroup composition law `ψ^k ∘ ψ^m = ψ^(k * m)`. -/
  psi_comp : ∀ k m : ℕ, (psi k).comp (psi m) = psi (k * m)
  /-- Augmentation invariance `ε ∘ ψ^k = ε`. -/
  eps_comp_psi : ∀ k : ℕ, eps.comp (psi k) = eps
  /-- Kratzer-Soule graded eigenvalue law `ψ^k(x) - k^j • x ∈ fil (j + 1)` for `k, j ≥ 1`. -/
  psi_sub_pow_mem : ∀ ⦃k j : ℕ⦄, 1 ≤ k → 1 ≤ j → ∀ ⦃x : R⦄,
    x ∈ fil j → psi k x - (k ^ j : ℕ) • x ∈ fil (j + 1)

/-- Universal Adams annihilator polynomial $\Phi_{k, m, N}(X) = \prod_{j=m}^N (X - k^j)$. -/
noncomputable def adamsAnnihilatorPoly (k m N : ℕ) : Polynomial ℤ :=
  ∏ j ∈ Finset.Icc m N, (Polynomial.X - Polynomial.C ((k ^ j : ℕ) : ℤ))

namespace AugmentedGammaFiltration

variable {R : Type u} [CommRing R] (G : AugmentedGammaFiltration R)

/-- `G.fil` is antitone (`i ≤ j → G.fil j ≤ G.fil i`). -/
theorem antitone_fil : Antitone G.fil := G.fil_antitone

/-- Pointwise evaluation of `ψ^1(x) = x`. -/
@[simp] theorem psi_one_apply (x : R) : G.psi 1 x = x := by rw [G.psi_one, RingHom.id_apply]

/-- Pointwise composition `ψ^k(ψ^m(x)) = ψ^(k * m)(x)`. -/
@[simp] theorem psi_comp_apply (k m : ℕ) (x : R) : G.psi k (G.psi m x) = G.psi (k * m) x := by
  simpa using RingHom.congr_fun (G.psi_comp k m) x

/-- Pointwise augmentation invariance `ε(ψ^k(x)) = ε(x)`. -/
@[simp] theorem eps_psi_apply (k : ℕ) (x : R) : G.eps (G.psi k x) = G.eps x := by
  simpa using RingHom.congr_fun (G.eps_comp_psi k) x

/-- Direct augmentation splitting `x - ε(x) • 1 ∈ fil 1`. -/
theorem sub_eps_zsmul_one_mem_fil_one (x : R) : x - G.eps x • (1 : R) ∈ G.fil 1 := by
  rw [G.fil_one, RingHom.mem_ker, map_sub, map_zsmul, map_one, smul_eq_mul, mul_one, sub_self]

/-- Weight-`0` congruence `ψ^k(x) - x ∈ fil 1` on all of `R`. -/
theorem psi_sub_self_mem_fil_one (k : ℕ) (x : R) : G.psi k x - x ∈ G.fil 1 := by
  rw [G.fil_one, RingHom.mem_ker, map_sub, G.eps_psi_apply, sub_self]

/-- Unified graded eigenvalue law `G.psi k x - (k ^ j : ℕ) • x ∈ G.fil (j + 1)` for `j ≥ 0`. -/
theorem psi_sub_pow_mem_all {k : ℕ} (hk : 1 ≤ k) (j : ℕ) {x : R} (hx : x ∈ G.fil j) :
    G.psi k x - (k ^ j : ℕ) • x ∈ G.fil (j + 1) := by
  rcases j with _ | m
  · simpa using G.psi_sub_self_mem_fil_one k x
  · exact G.psi_sub_pow_mem hk (Nat.succ_pos m) hx

/-- Every filtration step `G.fil j` is invariant under `G.psi k` for `k ≥ 1`. -/
theorem psi_mem_fil {k : ℕ} (hk : 1 ≤ k) (j : ℕ) {x : R} (hx : x ∈ G.fil j) :
    G.psi k x ∈ G.fil j := by
  have hsum := (G.fil j).add_mem (G.fil_antitone (Nat.le_succ j) (G.psi_sub_pow_mem_all hk j hx))
    ((G.fil j).nsmul_mem hx (k ^ j))
  rwa [sub_add_cancel] at hsum

/-- Multiplicative eigenvalue propagation `ψ^k(x * y) - k^(i+j) • (x * y) ∈ F^(i+j+1)` on `G`. -/
theorem psi_sub_pow_mem_succ_of_mul {k i j : ℕ} {x y : R} (hx : x ∈ G.fil i) (hy : y ∈ G.fil j)
    (hpx : G.psi k x - (k ^ i : ℕ) • x ∈ G.fil (i + 1))
    (hpy : G.psi k y - (k ^ j : ℕ) • y ∈ G.fil (j + 1)) :
    x * y ∈ G.fil (i + j) ∧
      G.psi k (x * y) - (k ^ (i + j) : ℕ) • (x * y) ∈ G.fil (i + j + 1) := by
  obtain ⟨hxy, hstep⟩ :=
    endomorphism_sub_nsmul_mem_succ_of_mul G.antitone_fil G.mul_fil_le (G.psi k) hx hy hpx hpy
  rw [← pow_add k i j] at hstep
  exact ⟨hxy, hstep⟩

/-! ### Adams linear endomorphisms, annihilator polynomials, and nilpotent annihilation -/

/-- `ℤ`-linear endomorphism of `R` induced by `G.psi k`. -/
def adamsEnd (k : ℕ) : Module.End ℤ R where
  toFun := G.psi k
  map_add' := map_add (G.psi k)
  map_smul' _ _ := by simp

/-- Pointwise evaluation of `adamsEnd G k`. -/
@[simp] theorem adamsEnd_apply (k : ℕ) (x : R) : G.adamsEnd k x = G.psi k x := by rfl

/-- `adamsEnd G 1` is the identity `ℤ`-linear endomorphism `1`. -/
@[simp] theorem adamsEnd_one : G.adamsEnd 1 = 1 := LinearMap.ext fun _ ↦ by simp

/-- Semigroup law `adamsEnd G k * adamsEnd G m = adamsEnd G (k * m)` in `Module.End ℤ R`. -/
theorem adamsEnd_mul (k m : ℕ) : G.adamsEnd k * G.adamsEnd m = G.adamsEnd (k * m) :=
  LinearMap.ext fun _ ↦ by simp

/-- Pairwise commutativity `Commute (adamsEnd G k) (adamsEnd G m)` in `Module.End ℤ R`. -/
theorem commute_adamsEnd (k m : ℕ) : Commute (G.adamsEnd k) (G.adamsEnd m) := by
  change G.adamsEnd k * G.adamsEnd m = G.adamsEnd m * G.adamsEnd k
  rw [G.adamsEnd_mul, G.adamsEnd_mul, mul_comm]

/-- Shifted Adams linear operator $\psi^k - k^j \cdot \mathrm{id}$ in `Module.End ℤ R`. -/
def adamsShiftEnd (k j : ℕ) : Module.End ℤ R :=
  G.adamsEnd k - (k ^ j : ℕ) • (1 : Module.End ℤ R)

/-- Pointwise evaluation of `adamsShiftEnd G k j`. -/
@[simp] theorem adamsShiftEnd_apply (k j : ℕ) (x : R) :
    G.adamsShiftEnd k j x = G.psi k x - (k ^ j : ℕ) • x := by rfl

/-- Finite product $\prod_{j=m}^N (\psi^k - k^j \cdot \mathrm{id})$ in `Module.End ℤ R`. -/
noncomputable def adamsProdEnd (k m N : ℕ) : Module.End ℤ R :=
  Polynomial.aeval (G.adamsEnd k) (adamsAnnihilatorPoly k m N)

/-- Empty-interval normalization `adamsProdEnd G k m N = 1` when `N < m`. -/
@[simp] theorem adamsProdEnd_of_gt (k : ℕ) {m N : ℕ} (h : N < m) :
    G.adamsProdEnd k m N = 1 := by
  simp [adamsProdEnd, adamsAnnihilatorPoly, Finset.Icc_eq_empty (not_le.mpr h)]

/-- Evaluation of `X - C (k ^ j)` at `adamsEnd G k` equals `adamsShiftEnd G k j`. -/
theorem aeval_X_sub_pow_eq_adamsShiftEnd (k j : ℕ) :
    Polynomial.aeval (G.adamsEnd k) (Polynomial.X - Polynomial.C ((k ^ j : ℕ) : ℤ)) =
      G.adamsShiftEnd k j :=
  LinearMap.ext fun _ ↦ by simp [adamsShiftEnd, nsmul_eq_mul]

/-- Left-peeling factorization of `adamsProdEnd G k m N` for `m ≤ N`. -/
theorem adamsProdEnd_insert_left (k : ℕ) {m N : ℕ} (hmN : m ≤ N) (x : R) :
    G.adamsProdEnd k m N x = G.adamsProdEnd k (m + 1) N (G.psi k x - (k ^ m : ℕ) • x) := by
  have hIcc : Finset.Icc m N = insert m (Finset.Icc (m + 1) N) :=
    Finset.ext fun j ↦ by
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
  have hop : G.adamsProdEnd k m N = G.adamsProdEnd k (m + 1) N * G.adamsShiftEnd k m := by
    rw [adamsProdEnd, adamsAnnihilatorPoly, hIcc, Finset.prod_insert (by simp), mul_comm,
      ← adamsAnnihilatorPoly, map_mul, aeval_X_sub_pow_eq_adamsShiftEnd, ← adamsProdEnd]
  rw [hop, mul_apply_eq_comp, adamsShiftEnd_apply]

/-- Right-peeling factorization of `adamsProdEnd G k m (N + 1)` for `m ≤ N + 1`. -/
theorem adamsProdEnd_succ_right (k : ℕ) {m N : ℕ} (hm : m ≤ N + 1) (x : R) :
    G.adamsProdEnd k m (N + 1) x = G.adamsShiftEnd k (N + 1) (G.adamsProdEnd k m N x) := by
  have hIcc : Finset.Icc m (N + 1) = insert (N + 1) (Finset.Icc m N) :=
    Finset.ext fun j ↦ by
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
  have hop : G.adamsProdEnd k m (N + 1) = G.adamsShiftEnd k (N + 1) * G.adamsProdEnd k m N := by
    rw [adamsProdEnd, adamsAnnihilatorPoly, hIcc, Finset.prod_insert (by simp),
      ← adamsAnnihilatorPoly, map_mul, aeval_X_sub_pow_eq_adamsShiftEnd, ← adamsProdEnd]
  rw [hop, mul_apply_eq_comp]

/-- Polynomial eigenvalue congruence: for `P : Polynomial ℤ`, `k ≥ 1`, and `x ∈ G.fil j`,
`(aeval (G.adamsEnd k) P) x - P(k^j) • x ∈ G.fil (j + 1)`. -/
theorem aeval_adamsEnd_sub_eval_smul_mem_fil_succ {k : ℕ} (hk : 1 ≤ k) (j : ℕ)
    (P : Polynomial ℤ) {x : R} (hx : x ∈ G.fil j) :
    (Polynomial.aeval (G.adamsEnd k) P) x - (P.eval ((k ^ j : ℕ) : ℤ)) • x ∈ G.fil (j + 1) := by
  induction P using Polynomial.induction_on' with
  | add p q ihp ihq =>
    have heq : (Polynomial.aeval (G.adamsEnd k) (p + q)) x - ((p + q).eval ((k ^ j : ℕ) : ℤ)) • x =
        ((Polynomial.aeval (G.adamsEnd k) p) x - (p.eval ((k ^ j : ℕ) : ℤ)) • x) +
          ((Polynomial.aeval (G.adamsEnd k) q) x - (q.eval ((k ^ j : ℕ) : ℤ)) • x) := by
      rw [map_add, LinearMap.add_apply, Polynomial.eval_add, add_smul]
      abel
    exact heq ▸ (G.fil (j + 1)).add_mem ihp ihq
  | monomial n c =>
    have hpow : ∀ m : ℕ, ((G.adamsEnd k ^ m) x - (((k ^ j : ℕ) : ℤ) ^ m) • x) ∈ G.fil (j + 1) := by
      intro m
      induction m with
      | zero => simp
      | succ m ihm =>
        have hid : G.psi k ((G.adamsEnd k ^ m) x - (((k ^ j : ℕ) : ℤ) ^ m) • x) +
            (((k ^ j : ℕ) : ℤ) ^ m) • (G.psi k x - (k ^ j : ℕ) • x) =
              (G.adamsEnd k ^ (m + 1)) x - (((k ^ j : ℕ) : ℤ) ^ (m + 1)) • x := by
          rw [pow_succ', mul_apply_eq_comp, adamsEnd_apply, pow_succ', map_sub, map_zsmul,
            smul_sub, zsmul_eq_mul, zsmul_eq_mul, zsmul_eq_mul, nsmul_eq_mul]
          push_cast
          ring
        exact hid ▸ (G.fil (j + 1)).add_mem (G.psi_mem_fil hk (j + 1) ihm)
          ((G.fil (j + 1)).toAddSubgroup.zsmul_mem (G.psi_sub_pow_mem_all hk j hx) _)
    have hmon : (Polynomial.aeval (G.adamsEnd k) (Polynomial.monomial n c)) x -
          ((Polynomial.monomial n c).eval ((k ^ j : ℕ) : ℤ)) • x =
        c • ((G.adamsEnd k ^ n) x - (((k ^ j : ℕ) : ℤ) ^ n) • x) := by
      rw [Polynomial.aeval_monomial, Polynomial.eval_monomial, Algebra.algebraMap_eq_smul_one,
        smul_mul_assoc, one_mul, LinearMap.smul_apply, smul_sub, smul_smul]
    exact hmon ▸ (G.fil (j + 1)).toAddSubgroup.zsmul_mem (hpow n) c

/-- Universal filtration shift theorem: for $k \ge 1$ and $x \in F^m R$,
$\bigl(\prod_{j=m}^N (\psi^k - k^j \cdot \mathrm{id})\bigr)(x) \in F^{N+1} R$. -/
theorem adamsProdEnd_mem_fil {k : ℕ} (hk : 1 ≤ k) (m N : ℕ) {x : R} (hx : x ∈ G.fil m) :
    G.adamsProdEnd k m N x ∈ G.fil (N + 1) := by
  have hadd : ∀ (d a : ℕ) {y : R}, y ∈ G.fil a →
      G.adamsProdEnd k a (a + d) y ∈ G.fil (a + d + 1) := fun d ↦ by
    induction d with
    | zero =>
      intro a y hy
      simp only [Nat.add_zero]
      rw [G.adamsProdEnd_insert_left k (le_refl a) y,
        G.adamsProdEnd_of_gt k (Nat.lt_succ_self a), one_apply_eq_self]
      exact G.psi_sub_pow_mem_all hk a hy
    | succ d ih =>
      intro a y hy
      rw [G.adamsProdEnd_insert_left k (Nat.le_add_right a (d + 1)) y,
        show a + (d + 1) = (a + 1) + d by omega]
      exact ih (a + 1) (G.psi_sub_pow_mem_all hk a hy)
  by_cases hgt : N < m
  · rw [G.adamsProdEnd_of_gt k hgt, one_apply_eq_self]
    exact G.fil_antitone (by omega : N + 1 ≤ m) hx
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp hgt)
    exact hadd d m hx

/-- Universal whole-ring shift $\bigl(\prod_{j=0}^N (\psi^k - k^j)\bigr)(x) \in F^{N+1} R$. -/
theorem adamsProdEnd_zero_mem_fil {k : ℕ} (hk : 1 ≤ k) (N : ℕ) (x : R) :
    G.adamsProdEnd k 0 N x ∈ G.fil (N + 1) :=
  G.adamsProdEnd_mem_fil hk 0 N (G.fil_zero ▸ Submodule.mem_top)

/-- Nilpotent annihilation on $F^m R$: if $F^{N+1} R = \bot$, `adamsProdEnd G k m N` vanishes. -/
theorem prod_adams_sub_pow_eq_zero_of_mem_fil {k : ℕ} (hk : 1 ≤ k) {N : ℕ}
    (hbot : G.fil (N + 1) = ⊥) (m : ℕ) {x : R} (hx : x ∈ G.fil m) :
    G.adamsProdEnd k m N x = 0 := by
  have hmem := G.adamsProdEnd_mem_fil hk m N hx
  rwa [hbot, Submodule.mem_bot] at hmem

/-- Nilpotent $\gamma$-filtration annihilation on $\ker(\varepsilon) = F^1 R$. -/
theorem prod_adams_sub_pow_eq_zero_of_mem_ker {k : ℕ} (hk : 1 ≤ k) {N : ℕ}
    (hbot : G.fil (N + 1) = ⊥) {x : R} (hx : x ∈ RingHom.ker G.eps) :
    G.adamsProdEnd k 1 N x = 0 :=
  G.prod_adams_sub_pow_eq_zero_of_mem_fil hk hbot 1 (G.fil_one.symm ▸ hx)

/-- **Kratzer-Soule Nilpotent $\gamma$-Filtration Polynomial Annihilation Theorem**:
if $F^{N+1} R = \bot$, then $\bigl(\prod_{j=0}^N (\psi^k - k^j \cdot \mathrm{id})\bigr)(x) = 0$. -/
theorem prod_adams_sub_pow_eq_zero {k : ℕ} (hk : 1 ≤ k) {N : ℕ}
    (hbot : G.fil (N + 1) = ⊥) (x : R) :
    G.adamsProdEnd k 0 N x = 0 := by
  have hmem := G.adamsProdEnd_zero_mem_fil hk N x
  rwa [hbot, Submodule.mem_bot] at hmem

end AugmentedGammaFiltration

/-! ### Polynomial Adams endomorphisms and the projective-space Grothendieck ring $R_N$ -/

section ProjectiveSpaceModel

/-- Adams endomorphism $\psi^k : \mathbb{Z}[T] \to \mathbb{Z}[T]$, $T \mapsto (1 + T)^k - 1$. -/
noncomputable def polyAdamsHom (k : ℕ) : Polynomial ℤ →+* Polynomial ℤ :=
  Polynomial.eval₂RingHom Polynomial.C ((1 + Polynomial.X) ^ k - 1)

/-- `polyAdamsHom k` fixes constant polynomials `C c`. -/
theorem polyAdamsHom_C (k : ℕ) (c : ℤ) :
    polyAdamsHom k (Polynomial.C c) = Polynomial.C c := by simp [polyAdamsHom]

/-- `polyAdamsHom k` maps `X` to `(1 + X) ^ k - 1`. -/
@[simp] theorem polyAdamsHom_X (k : ℕ) :
    polyAdamsHom k Polynomial.X = (1 + Polynomial.X) ^ k - 1 := by simp [polyAdamsHom]

/-- On the line element `1 + X`, `polyAdamsHom k` acts by `(1 + X) ^ k`. -/
@[simp] theorem polyAdamsHom_one_add_X (k : ℕ) :
    polyAdamsHom k (1 + Polynomial.X) = (1 + Polynomial.X) ^ k := by
  rw [map_add, map_one, polyAdamsHom_X]
  ring

/-- `polyAdamsHom 1` is the identity ring endomorphism on `Polynomial ℤ`. -/
@[simp] theorem polyAdamsHom_one : polyAdamsHom 1 = RingHom.id (Polynomial ℤ) :=
  Polynomial.ringHom_ext' (RingHom.ext fun _ ↦ by simp) (by simp)

/-- Semigroup composition `(polyAdamsHom k).comp (polyAdamsHom m) = polyAdamsHom (k * m)`. -/
theorem polyAdamsHom_comp (k m : ℕ) :
    (polyAdamsHom k).comp (polyAdamsHom m) = polyAdamsHom (k * m) := by
  refine Polynomial.ringHom_ext' (RingHom.ext fun _ ↦ by simp) ?_
  simp only [RingHom.comp_apply, polyAdamsHom_X, map_sub, map_pow, map_add, map_one]
  rw [add_sub_cancel, ← pow_mul]

/-- Augmentation homomorphism $\varepsilon : \mathbb{Z}[T] \to \mathbb{Z}$ evaluating at $T = 0$. -/
def polyAugHom : Polynomial ℤ →+* ℤ := Polynomial.evalRingHom 0

/-- Augmentation invariance `polyAugHom.comp (polyAdamsHom k) = polyAugHom`. -/
theorem polyAugHom_comp_polyAdamsHom (k : ℕ) :
    polyAugHom.comp (polyAdamsHom k) = polyAugHom :=
  Polynomial.ringHom_ext' (RingHom.ext fun _ ↦ by simp [polyAugHom]) (by simp [polyAugHom])

/-- `X` divides `polyAdamsHom k X = (1 + X) ^ k - 1` in `Polynomial ℤ`. -/
theorem X_dvd_polyAdamsHom_X (k : ℕ) : Polynomial.X ∣ polyAdamsHom k Polynomial.X := by
  rw [polyAdamsHom_X]
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep : (1 + Polynomial.X : Polynomial ℤ) ^ (k + 1) - 1 =
        ((1 + Polynomial.X) ^ k - 1) * (1 + Polynomial.X) + Polynomial.X := by ring
    exact hstep ▸ dvd_add (dvd_mul_of_dvd_left ih _) dvd_rfl

/-- Linearization congruence $X^2 \mid (\psi^k(X) - k X)$ in $\mathbb{Z}[X]$. -/
theorem X_sq_dvd_polyAdamsHom_X_sub (k : ℕ) :
    Polynomial.X ^ 2 ∣ (polyAdamsHom k Polynomial.X - k • Polynomial.X) := by
  rw [polyAdamsHom_X]
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep : (1 + Polynomial.X : Polynomial ℤ) ^ (k + 1) - 1 - (k + 1 : ℕ) • Polynomial.X =
        ((1 + Polynomial.X) ^ k - 1 - k • Polynomial.X) * (1 + Polynomial.X) +
          (k : Polynomial ℤ) * Polynomial.X ^ 2 := by
      rw [nsmul_eq_mul, nsmul_eq_mul]
      push_cast
      ring
    exact hstep ▸ dvd_add (dvd_mul_of_dvd_left ih _)
      (dvd_mul_left (Polynomial.X ^ 2) (k : Polynomial ℤ))

/-- Ideal filtration $F^j(\mathbb{Z}[T]) = (T^j)$ on untruncated $\mathbb{Z}[T]$. -/
noncomputable def polyFilIdeal (j : ℕ) : Ideal (Polynomial ℤ) :=
  Ideal.span ({Polynomial.X ^ j} : Set (Polynomial ℤ))

/-- Zeroth step `polyFilIdeal 0 = ⊤`. -/
@[simp] theorem polyFilIdeal_zero : polyFilIdeal 0 = ⊤ := by simp [polyFilIdeal]

/-- First step `polyFilIdeal 1 = ker polyAugHom`. -/
theorem polyFilIdeal_one : polyFilIdeal 1 = RingHom.ker polyAugHom := by
  ext p
  simp only [polyFilIdeal, pow_one, Ideal.mem_span_singleton, Polynomial.X_dvd_iff,
    RingHom.mem_ker, polyAugHom, Polynomial.coe_evalRingHom, ← Polynomial.coeff_zero_eq_eval_zero]

/-- `polyFilIdeal` is antitone. -/
theorem polyFilIdeal_antitone : Antitone polyFilIdeal :=
  fun _ _ hij ↦ Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow Polynomial.X hij)

/-- Exact multiplicativity `polyFilIdeal i * polyFilIdeal j = polyFilIdeal (i + j)`. -/
theorem mul_polyFilIdeal_eq (i j : ℕ) :
    polyFilIdeal i * polyFilIdeal j = polyFilIdeal (i + j) := by
  rw [polyFilIdeal, polyFilIdeal, polyFilIdeal, Ideal.span_singleton_mul_span_singleton, pow_add]

private lemma polyAdamsHom_X_pow_sub_mem (k m : ℕ) :
    polyAdamsHom k (Polynomial.X ^ (m + 1)) - (k ^ (m + 1) : ℕ) • (Polynomial.X ^ (m + 1)) ∈
      polyFilIdeal (m + 2) := by
  induction m with
  | zero => simpa [polyFilIdeal] using Ideal.mem_span_singleton.mpr (X_sq_dvd_polyAdamsHom_X_sub k)
  | succ m ihm =>
    have h1 : polyAdamsHom k Polynomial.X - (k ^ 1 : ℕ) • Polynomial.X ∈ polyFilIdeal 2 := by
      simpa [polyFilIdeal] using Ideal.mem_span_singleton.mpr (X_sq_dvd_polyAdamsHom_X_sub k)
    obtain ⟨_, hstep⟩ := endomorphism_sub_nsmul_mem_succ_of_mul polyFilIdeal_antitone
      (fun a b ↦ (mul_polyFilIdeal_eq a b).le) (polyAdamsHom k)
      (Ideal.subset_span rfl) (by simp [polyFilIdeal]) ihm h1
    rwa [← pow_add k (m + 1) 1, ← pow_succ Polynomial.X (m + 1)] at hstep

/-- Graded eigenvalue congruence $\psi^k(p) - k^j p \in (X^{j+1})$ for $p \in (X^j)$ ($j \ge 1$). -/
theorem polyAdamsHom_sub_pow_mem (k : ℕ) {j : ℕ} (hj : 1 ≤ j)
    {p : Polynomial ℤ} (hp : p ∈ polyFilIdeal j) :
    polyAdamsHom k p - (k ^ j : ℕ) • p ∈ polyFilIdeal (j + 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, (Nat.sub_add_cancel hj).symm⟩
  obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hp
  have hq_diff : polyAdamsHom k q - q ∈ polyFilIdeal 1 := by
    have hc : polyAugHom (polyAdamsHom k q) = polyAugHom q :=
      RingHom.congr_fun (polyAugHom_comp_polyAdamsHom k) q
    rw [polyFilIdeal_one, RingHom.mem_ker, map_sub, hc, sub_self]
  have hpow_mem : polyAdamsHom k (Polynomial.X ^ (m + 1)) ∈ polyFilIdeal (m + 1) := by
    rw [map_pow, polyFilIdeal, Ideal.mem_span_singleton]
    exact pow_dvd_pow_of_dvd (X_dvd_polyAdamsHom_X k) (m + 1)
  have hterm1 :
      (polyAdamsHom k q - q) * polyAdamsHom k (Polynomial.X ^ (m + 1)) ∈ polyFilIdeal (m + 2) := by
    have hmem := Ideal.mul_mem_mul hq_diff hpow_mem
    rwa [mul_polyFilIdeal_eq, Nat.add_comm 1 (m + 1)] at hmem
  have hid : polyAdamsHom k (Polynomial.X ^ (m + 1) * q) -
        (k ^ (m + 1) : ℕ) • (Polynomial.X ^ (m + 1) * q) =
      (polyAdamsHom k q - q) * polyAdamsHom k (Polynomial.X ^ (m + 1)) +
        q * (polyAdamsHom k (Polynomial.X ^ (m + 1)) -
          (k ^ (m + 1) : ℕ) • Polynomial.X ^ (m + 1)) := by
    rw [map_mul, nsmul_eq_mul, nsmul_eq_mul]
    ring
  exact hid ▸ (polyFilIdeal (m + 2)).add_mem hterm1
    (Ideal.mul_mem_left _ q (polyAdamsHom_X_pow_sub_mem k m))

/-- Infinite-length `AugmentedGammaFiltration` on $\mathbb{Z}[T]$ with $F^j = (T^j)$ and
$\psi^k(1 + T) = (1 + T)^k$. -/
noncomputable def polyFiltration : AugmentedGammaFiltration (Polynomial ℤ) where
  eps := polyAugHom
  fil := polyFilIdeal
  fil_zero := polyFilIdeal_zero
  fil_one := polyFilIdeal_one
  fil_antitone := polyFilIdeal_antitone
  mul_fil_le i j := (mul_polyFilIdeal_eq i j).le
  psi := polyAdamsHom
  psi_one := polyAdamsHom_one
  psi_comp := polyAdamsHom_comp
  eps_comp_psi := polyAugHom_comp_polyAdamsHom
  psi_sub_pow_mem {k _j} _hk hj {_p} hp := polyAdamsHom_sub_pow_mem k hj hp

/-- Truncated polynomial ring $R_N = \mathbb{Z}[T] / (T^{N+1})$ modeling $K_0(\mathbb{P}^N)$. -/
abbrev ProjSpaceRing (N : ℕ) : Type :=
  Polynomial ℤ ⧸ Ideal.span ({Polynomial.X ^ (N + 1)} : Set (Polynomial ℤ))

/-- Canonical rank-zero hyperplane generator $t = T \bmod T^{N+1} \in R_N$. -/
@[expose]
noncomputable def projSpaceGen (N : ℕ) : ProjSpaceRing N :=
  Ideal.Quotient.mk _ Polynomial.X

/-- Tautological line element $\ell_N = 1 + t = [\mathcal{O}(1)] \in R_N$. -/
@[expose]
noncomputable def projSpaceLine (N : ℕ) : ProjSpaceRing N :=
  1 + projSpaceGen N

/-- Nilpotence $t^{N+1} = 0$ in $R_N = \mathbb{Z}[T] / (T^{N+1})$. -/
@[simp] theorem projSpaceGen_pow_succ_eq_zero (N : ℕ) : projSpaceGen N ^ (N + 1) = 0 := by
  rw [projSpaceGen, ← map_pow, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span rfl

/-- Virtual-rank augmentation $\varepsilon_N : R_N \to \mathbb{Z}$ induced by $T \mapsto 0$. -/
noncomputable def projSpaceEps (N : ℕ) : ProjSpaceRing N →+* ℤ :=
  Ideal.Quotient.lift (Ideal.span ({Polynomial.X ^ (N + 1)} : Set (Polynomial ℤ))) polyAugHom
    fun _ hp ↦ by
      obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hp
      rw [polyAugHom, Polynomial.coe_evalRingHom, ← Polynomial.coeff_zero_eq_eval_zero]
      exact Polynomial.X_pow_dvd_iff.mp (dvd_mul_right (Polynomial.X ^ (N + 1)) q) 0
        (Nat.succ_pos N)

/-- Evaluation of `projSpaceEps N` on `mk p`. -/
@[simp] theorem projSpaceEps_mk (N : ℕ) (p : Polynomial ℤ) :
    projSpaceEps N (Ideal.Quotient.mk _ p) = polyAugHom p :=
  Ideal.Quotient.lift_mk _ _ _

/-- Adams ring endomorphism $\psi^k : R_N \to R_N$ induced by $\psi^k(1 + T) = (1 + T)^k$. -/
noncomputable def projSpaceAdamsHom (N k : ℕ) : ProjSpaceRing N →+* ProjSpaceRing N :=
  Ideal.Quotient.lift (Ideal.span ({Polynomial.X ^ (N + 1)} : Set (Polynomial ℤ)))
    ((Ideal.Quotient.mk (Ideal.span ({Polynomial.X ^ (N + 1)} : Set (Polynomial ℤ)))).comp
      (polyAdamsHom k))
    fun _ hp ↦ by
      obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hp
      rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem, map_mul, map_pow]
      exact Ideal.mul_mem_right _ (Ideal.span ({Polynomial.X ^ (N + 1)} : Set (Polynomial ℤ)))
        (Ideal.mem_span_singleton.mpr (pow_dvd_pow_of_dvd (X_dvd_polyAdamsHom_X k) (N + 1)))

/-- Evaluation of `projSpaceAdamsHom N k` on `mk p`. -/
@[simp] theorem projSpaceAdamsHom_mk (N k : ℕ) (p : Polynomial ℤ) :
    projSpaceAdamsHom N k (Ideal.Quotient.mk _ p) = Ideal.Quotient.mk _ (polyAdamsHom k p) :=
  Ideal.Quotient.lift_mk _ _ _

/-- Action $\psi^k(1 + t) = (1 + t)^k$ on `projSpaceLine N`. -/
@[simp] theorem projSpaceAdamsHom_line (N k : ℕ) :
    projSpaceAdamsHom N k (projSpaceLine N) = projSpaceLine N ^ k := by
  change projSpaceAdamsHom N k (Ideal.Quotient.mk _ (1 + Polynomial.X)) = _
  rw [projSpaceAdamsHom_mk, polyAdamsHom_one_add_X, map_pow]
  rfl

/-- Principal ideal filtration $F^j R_N = (t^j)$ on $R_N = \mathbb{Z}[T]/(T^{N+1})$. -/
noncomputable def projSpaceFilIdeal (N j : ℕ) : Ideal (ProjSpaceRing N) :=
  Ideal.span ({projSpaceGen N ^ j} : Set (ProjSpaceRing N))

/-- Multiplicativity $(t^i) \cdot (t^j) = (t^{i+j})$ of `projSpaceFilIdeal N`. -/
theorem mul_projSpaceFilIdeal_eq (N i j : ℕ) :
    projSpaceFilIdeal N i * projSpaceFilIdeal N j = projSpaceFilIdeal N (i + j) := by
  unfold projSpaceFilIdeal
  rw [Ideal.span_singleton_mul_span_singleton, ← pow_add (projSpaceGen N) i j]

/-- Concrete length-$N$ `AugmentedGammaFiltration` on $R_N = \mathbb{Z}[T]/(T^{N+1})$. -/
noncomputable def projSpaceFiltration (N : ℕ) : AugmentedGammaFiltration (ProjSpaceRing N) where
  eps := projSpaceEps N
  fil := projSpaceFilIdeal N
  fil_zero := by simp [projSpaceFilIdeal]
  fil_one := by
    ext x
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    simp only [projSpaceFilIdeal, pow_one, Ideal.mem_span_singleton, RingHom.mem_ker,
      projSpaceEps_mk]
    refine ⟨?_, fun hp0 ↦ ?_⟩
    · rintro ⟨r, hr⟩
      obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective r
      have hmk : Ideal.Quotient.mk
          (Ideal.span ({Polynomial.X ^ (N + 1)} : Set (Polynomial ℤ))) p =
            Ideal.Quotient.mk _ (Polynomial.X * q) := by
        simpa [projSpaceGen, map_mul] using hr
      have hdvd := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp hmk)
      have h0 := Polynomial.X_pow_dvd_iff.mp hdvd 0 (Nat.succ_pos N)
      rw [Polynomial.coeff_sub, Polynomial.coeff_X_mul_zero, sub_zero] at h0
      rwa [polyAugHom, Polynomial.coe_evalRingHom, ← Polynomial.coeff_zero_eq_eval_zero]
    · have hp_mem : p ∈ polyFilIdeal 1 := by rwa [polyFilIdeal_one, RingHom.mem_ker]
      obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hp_mem
      exact ⟨Ideal.Quotient.mk _ q, by simp [projSpaceGen, map_mul]⟩
  fil_antitone _ _ hij :=
    Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow (projSpaceGen N) hij)
  mul_fil_le i j := (mul_projSpaceFilIdeal_eq N i j).le
  psi := projSpaceAdamsHom N
  psi_one := Ideal.Quotient.ringHom_ext (RingHom.ext fun p ↦ by simp)
  psi_comp k m := Ideal.Quotient.ringHom_ext (RingHom.ext fun p ↦ by simp [← polyAdamsHom_comp])
  eps_comp_psi k := Ideal.Quotient.ringHom_ext (RingHom.ext fun p ↦ by
    simpa using RingHom.congr_fun (polyAugHom_comp_polyAdamsHom k) p)
  psi_sub_pow_mem {k j} _hk hj {x} hx := by
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp hx
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective r
    have hq_mem : Polynomial.X ^ j * q ∈ polyFilIdeal j := Ideal.mem_span_singleton.mpr ⟨q, rfl⟩
    obtain ⟨s, hs⟩ := Ideal.mem_span_singleton.mp (polyAdamsHom_sub_pow_mem k hj hq_mem)
    have hmk := congrArg
      (Ideal.Quotient.mk (Ideal.span ({Polynomial.X ^ (N + 1)} : Set (Polynomial ℤ)))) hs
    exact Ideal.mem_span_singleton.mpr ⟨Ideal.Quotient.mk _ s,
      by simpa [projSpaceGen, map_sub, map_nsmul, map_mul, map_pow] using hmk⟩

/-- Filtration step `j` of `projSpaceFiltration N` is `projSpaceFilIdeal N j`. -/
@[simp] theorem projSpaceFiltration_fil (N j : ℕ) :
    (projSpaceFiltration N).fil j = projSpaceFilIdeal N j := by rfl

/-- Explicit graded eigenvalue congruence $\psi^k(t^j) - k^j t^j \in (t^{j+1})$ in $R_N$. -/
theorem projSpace_psi_pow_sub_pow_mem (N : ℕ) {k : ℕ} (hk : 1 ≤ k) (j : ℕ) :
    (projSpaceFiltration N).psi k (projSpaceGen N ^ j) -
        (k ^ j : ℕ) • (projSpaceGen N ^ j) ∈ projSpaceFilIdeal N (j + 1) :=
  (projSpaceFiltration N).psi_sub_pow_mem_all hk j (Ideal.subset_span rfl)

/-- Nilpotence $F^{N+1} R_N = (t^{N+1}) = \bot$ of the length-$N$ projective-space filtration. -/
theorem projSpaceFiltration_fil_succ_eq_bot (N : ℕ) :
    (projSpaceFiltration N).fil (N + 1) = ⊥ := by
  rw [projSpaceFiltration_fil, projSpaceFilIdeal, projSpaceGen_pow_succ_eq_zero,
    Ideal.span_singleton_eq_bot]

/-- Polynomial annihilation $\prod_{j=0}^N (\psi^k - k^j \cdot \mathrm{id}) = 0$ on $R_N$. -/
theorem projSpace_prod_adams_sub_pow_eq_zero (N : ℕ) {k : ℕ} (hk : 1 ≤ k) (x : ProjSpaceRing N) :
    (projSpaceFiltration N).adamsProdEnd k 0 N x = 0 :=
  (projSpaceFiltration N).prod_adams_sub_pow_eq_zero hk (projSpaceFiltration_fil_succ_eq_bot N) x

end ProjectiveSpaceModel

/-! ### Sharpness counterexamples: infinite $\gamma$-length and single-factor omission -/

section SharpnessCounterexamples

/-- Every filtration step $F^j(\mathbb{Z}[T]) = (T^j)$ on untruncated $\mathbb{Z}[T]$ is nonzero. -/
theorem polyFiltration_fil_ne_bot (j : ℕ) : polyFiltration.fil j ≠ ⊥ := by
  intro hbot
  have hmem : Polynomial.X ^ j ∈ polyFiltration.fil j := Ideal.subset_span rfl
  rw [hbot, Submodule.mem_bot] at hmem
  exact pow_ne_zero j Polynomial.X_ne_zero hmem

/-- Separation $\bigcap_{j \ge 0} (T^j) = 0$ of the filtration on $\mathbb{Z}[T]$. -/
theorem iInf_polyFiltration_fil_eq_bot : (⨅ j : ℕ, polyFiltration.fil j) = ⊥ := by
  rw [eq_bot_iff]
  intro p hp
  rw [Submodule.mem_bot]
  ext d
  rw [Polynomial.coeff_zero]
  exact Polynomial.X_pow_dvd_iff.mp
    (Ideal.mem_span_singleton.mp ((Submodule.mem_iInf _).mp hp (d + 1))) d (Nat.lt_succ_self d)

private def HasUnitTopCoeff (p : Polynomial ℤ) (d : ℕ) : Prop :=
  p.coeff d = 1 ∧ ∀ m, d < m → p.coeff m = 0

private lemma hasUnitTopCoeff_mul {p q : Polynomial ℤ} {d e : ℕ}
    (hp : HasUnitTopCoeff p d) (hq : HasUnitTopCoeff q e) : HasUnitTopCoeff (p * q) (d + e) := by
  refine ⟨?_, fun m hm ↦ ?_⟩
  · rw [Polynomial.coeff_mul, Finset.sum_eq_single (d, e)]
    · rw [hp.1, hq.1, mul_one]
    · intro ij hij hne
      have hsum := Finset.mem_antidiagonal.mp hij
      by_cases hi : d < ij.1
      · rw [hp.2 ij.1 hi, zero_mul]
      · have hne1 : ij.1 ≠ d := fun h1 ↦ hne (Prod.ext h1 (by omega))
        rw [hq.2 ij.2 (by omega : e < ij.2), mul_zero]
    · exact fun hnot ↦ False.elim (hnot (Finset.mem_antidiagonal.mpr rfl))
  · rw [Polynomial.coeff_mul]
    refine Finset.sum_eq_zero fun ij hij ↦ ?_
    have hsum := Finset.mem_antidiagonal.mp hij
    by_cases hi : d < ij.1
    · rw [hp.2 ij.1 hi, zero_mul]
    · rw [hq.2 ij.2 (by omega : e < ij.2), mul_zero]

private lemma hasUnitTopCoeff_one_add_X : HasUnitTopCoeff (1 + Polynomial.X : Polynomial ℤ) 1 := by
  refine ⟨by simp [Polynomial.coeff_one, Polynomial.coeff_X_one], fun m hm ↦ ?_⟩
  rw [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_X]
  simp [show ¬ m = 0 by omega, show ¬ 1 = m by omega]

private lemma hasUnitTopCoeff_pow {p : Polynomial ℤ} {d : ℕ}
    (hp : HasUnitTopCoeff p d) (r : ℕ) : HasUnitTopCoeff (p ^ r) (r * d) := by
  induction r with
  | zero =>
    rw [pow_zero, zero_mul]
    exact ⟨by simp, fun m hm ↦ by simp [Polynomial.coeff_one, show ¬ m = 0 by omega]⟩
  | succ r ih =>
    rw [pow_succ, Nat.succ_mul]
    exact hasUnitTopCoeff_mul ih hp

private lemma hasUnitTopCoeff_polyAdamsHom_X {k : ℕ} (hk : 2 ≤ k) :
    HasUnitTopCoeff (polyAdamsHom k Polynomial.X) k := by
  rw [polyAdamsHom_X]
  have hpow : HasUnitTopCoeff ((1 + Polynomial.X : Polynomial ℤ) ^ k) k := by
    simpa using hasUnitTopCoeff_pow hasUnitTopCoeff_one_add_X k
  exact ⟨by rw [Polynomial.coeff_sub, hpow.1, Polynomial.coeff_one,
      ite_eq_right (by omega : ¬ k = 0), sub_zero],
    fun m hm ↦ by rw [Polynomial.coeff_sub, hpow.2 m hm, Polynomial.coeff_one,
      ite_eq_right (by omega : ¬ m = 0), sub_zero]⟩

private lemma hasUnitTopCoeff_adamsShift_of_pos {k d : ℕ} (hk : 2 ≤ k) (hd : 1 ≤ d)
    {p : Polynomial ℤ} (hp : HasUnitTopCoeff p d) (j : ℕ) :
    HasUnitTopCoeff (polyFiltration.adamsShiftEnd k j p) (d * k) := by
  let g := polyAdamsHom k Polynomial.X
  have hg : HasUnitTopCoeff g k := hasUnitTopCoeff_polyAdamsHom_X hk
  have hp_sum : p = ∑ i ∈ Finset.range (d + 1), Polynomial.C (p.coeff i) * Polynomial.X ^ i := by
    ext m
    change p.coeff m = (Polynomial.lcoeff ℤ m)
      (∑ i ∈ Finset.range (d + 1), Polynomial.C (p.coeff i) * Polynomial.X ^ i)
    rw [map_sum]
    by_cases hm : m < d + 1
    · rw [Finset.sum_eq_single m (fun i _ hne ↦ by simp [hne.symm])
        (fun hnot ↦ False.elim (hnot (Finset.mem_range.mpr hm)))]
      simp
    · rw [Finset.sum_eq_zero fun i hi ↦ ?_]
      · exact hp.2 m (by omega)
      · have hi_lt := Finset.mem_range.mp hi
        simp [show m ≠ i by omega]
  have hpsi_sum :
      polyAdamsHom k p = ∑ i ∈ Finset.range (d + 1), Polynomial.C (p.coeff i) * g ^ i := by
    conv_lhs => rw [hp_sum]
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [map_mul, polyAdamsHom_C, map_pow]
  have hlow_zero : ∀ m, d * k ≤ m →
      (∑ i ∈ Finset.range d, Polynomial.C (p.coeff i) * g ^ i).coeff m = 0 := fun m hm ↦ by
    change (Polynomial.lcoeff ℤ m) (∑ i ∈ Finset.range d, Polynomial.C (p.coeff i) * g ^ i) = 0
    rw [map_sum]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have h1 : (i + 1) * k ≤ d * k := Nat.mul_le_mul_right k (Finset.mem_range.mp hi)
    rw [Nat.add_mul, one_mul] at h1
    rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul,
      (hasUnitTopCoeff_pow hg i).2 m (by omega : i * k < m), mul_zero]
  have hpsi_top : HasUnitTopCoeff (polyAdamsHom k p) (d * k) := by
    rw [hpsi_sum, Finset.sum_range_succ, hp.1, map_one, one_mul]
    have hgd := hasUnitTopCoeff_pow hg d
    exact ⟨by rw [Polynomial.coeff_add, hlow_zero (d * k) (le_refl _), zero_add, hgd.1],
      fun m hm ↦ by rw [Polynomial.coeff_add, hlow_zero m hm.le, hgd.2 m hm, add_zero]⟩
  have h2 : d * 2 ≤ d * k := Nat.mul_le_mul_left d hk
  have hdk_gt : d < d * k := by omega
  change HasUnitTopCoeff (polyAdamsHom k p - (k ^ j : ℕ) • p) (d * k)
  exact ⟨by rw [Polynomial.coeff_sub, hpsi_top.1, ← Polynomial.lcoeff_apply, map_nsmul,
      Polynomial.lcoeff_apply, hp.2 (d * k) hdk_gt, smul_zero, sub_zero],
    fun m hm ↦ by rw [Polynomial.coeff_sub, hpsi_top.2 m hm, ← Polynomial.lcoeff_apply, map_nsmul,
      Polynomial.lcoeff_apply, hp.2 m (lt_trans hdk_gt hm), smul_zero, sub_zero]⟩

private lemma hasUnitTopCoeff_polyFiltration_adamsProdEnd {k : ℕ} (hk : 2 ≤ k) (N : ℕ) :
    HasUnitTopCoeff (polyFiltration.adamsProdEnd k 0 N (1 + Polynomial.X)) (k ^ (N + 1)) := by
  induction N with
  | zero =>
    rw [pow_one, polyFiltration.adamsProdEnd_insert_left k (le_refl 0),
      polyFiltration.adamsProdEnd_of_gt k Nat.zero_lt_one, one_apply_eq_self]
    simpa [polyFiltration] using
      hasUnitTopCoeff_adamsShift_of_pos hk (le_refl 1) hasUnitTopCoeff_one_add_X 0
  | succ N ih =>
    rw [polyFiltration.adamsProdEnd_succ_right k (Nat.zero_le (N + 1)), pow_succ]
    exact hasUnitTopCoeff_adamsShift_of_pos hk (Nat.one_le_pow (N + 1) k (by omega)) ih (N + 1)

/-- **Infinite-Length Sharpness Theorem** ($k \ge 2$): on untruncated $\mathbb{Z}[T]$,
$\bigl(\prod_{j=0}^N (\psi^k - k^j \cdot \mathrm{id})\bigr)(1 + T) \ne 0$ for all $N$. -/
theorem polyFiltration_adamsProdEnd_ne_zero {k : ℕ} (hk : 2 ≤ k) (N : ℕ) :
    polyFiltration.adamsProdEnd k 0 N (1 + Polynomial.X) ≠ 0 := fun hzero ↦ by
  have htop := (hasUnitTopCoeff_polyFiltration_adamsProdEnd hk N).1
  rw [hzero, Polynomial.coeff_zero] at htop
  exact zero_ne_one htop

/-- **Infinite-Length Sharpness Corollary ($k = 2$)**: no finite product
$\prod_{j=0}^N (\psi^2 - 2^j \cdot \mathrm{id})$ annihilates $1 + T$ in $\mathbb{Z}[T]$. -/
theorem polyFiltration_adamsProdEnd_two_ne_zero (N : ℕ) :
    polyFiltration.adamsProdEnd 2 0 N (1 + Polynomial.X) ≠ 0 :=
  polyFiltration_adamsProdEnd_ne_zero (le_refl 2) N

/-- Factor-omitted Adams polynomial $\prod_{j \in \{0, \dots, N\} \setminus \{j_0\}} (X - k^j)$. -/
noncomputable def adamsOmittedPoly (k N j₀ : ℕ) : Polynomial ℤ :=
  ∏ j ∈ (Finset.Icc 0 N).erase j₀, (Polynomial.X - Polynomial.C ((k ^ j : ℕ) : ℤ))

/-- Factor-omitted Adams endomorphism $\prod_{j \ne j_0} (\psi^k - k^j \cdot \mathrm{id})$. -/
noncomputable def AugmentedGammaFiltration.adamsOmittedEnd {R : Type u} [CommRing R]
    (G : AugmentedGammaFiltration R) (k N j₀ : ℕ) : Module.End ℤ R :=
  Polynomial.aeval (G.adamsEnd k) (adamsOmittedPoly k N j₀)

/-- Evaluating `adamsOmittedPoly k N j₀` at `k ^ j₀` yields a nonzero integer for `k ≥ 2`. -/
theorem eval_adamsOmittedPoly_ne_zero {k : ℕ} (hk : 2 ≤ k) (N j₀ : ℕ) :
    (adamsOmittedPoly k N j₀).eval ((k ^ j₀ : ℕ) : ℤ) ≠ 0 := by
  rw [adamsOmittedPoly, Polynomial.eval_prod]
  refine Finset.prod_ne_zero_iff.mpr fun j hj ↦ ?_
  rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_ne_zero]
  exact fun hEq ↦ (Finset.mem_erase.mp hj).1.symm
    (Nat.pow_right_injective hk (Nat.cast_injective hEq))

/-- Nonzero multiples $c \cdot t^{j_0}$ ($c \ne 0$, $j_0 \le N$) never lie in $(t^{j_0 + 1})$. -/
theorem zsmul_projSpaceGen_pow_not_mem_succ {N j₀ : ℕ} (hj₀ : j₀ ≤ N) {c : ℤ} (hc : c ≠ 0) :
    c • (projSpaceGen N ^ j₀) ∉ (projSpaceFiltration N).fil (j₀ + 1) := by
  intro hmem
  rw [projSpaceFiltration_fil] at hmem
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp hmem
  obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective r
  have hmk : Ideal.Quotient.mk
      (Ideal.span ({Polynomial.X ^ (N + 1)} : Set (Polynomial ℤ)))
        ((c : Polynomial ℤ) * Polynomial.X ^ j₀) =
      Ideal.Quotient.mk _ (Polynomial.X ^ (j₀ + 1) * q) := by
    simpa [projSpaceGen, zsmul_eq_mul, map_mul, map_pow, map_intCast] using hr
  have hdvd := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp hmk)
  have hcoeff := Polynomial.X_pow_dvd_iff.mp hdvd j₀ (by omega : j₀ < N + 1)
  have hq_zero := Polynomial.X_pow_dvd_iff.mp (dvd_mul_right (Polynomial.X ^ (j₀ + 1)) q) j₀
    (Nat.lt_succ_self j₀)
  rw [Polynomial.coeff_sub, Polynomial.coeff_intCast_mul, Polynomial.coeff_X_pow_self, mul_one,
    hq_zero, sub_zero] at hcoeff
  exact hc hcoeff

/-- **Single-Factor Omission Sharpness Theorem** ($k \ge 2$): for $j_0 \le N$, omitting $j_0$ from
$\prod_{j=0}^N (\psi^k - k^j \cdot \mathrm{id})$ fails to annihilate $t^{j_0}$ in $R_N$. -/
theorem projSpace_adamsOmittedEnd_pow_ne_zero {N j₀ k : ℕ} (hj₀ : j₀ ≤ N) (hk : 2 ≤ k) :
    (projSpaceFiltration N).adamsOmittedEnd k N j₀ (projSpaceGen N ^ j₀) ≠ 0 := fun hzero ↦ by
  have hdiff := (projSpaceFiltration N).aeval_adamsEnd_sub_eval_smul_mem_fil_succ
    (by omega : 1 ≤ k) j₀ (adamsOmittedPoly k N j₀) (Ideal.subset_span rfl)
  change (projSpaceFiltration N).adamsOmittedEnd k N j₀ (projSpaceGen N ^ j₀) -
      ((adamsOmittedPoly k N j₀).eval ((k ^ j₀ : ℕ) : ℤ)) • (projSpaceGen N ^ j₀) ∈
    (projSpaceFiltration N).fil (j₀ + 1) at hdiff
  rw [hzero, zero_sub, ← neg_smul] at hdiff
  exact zsmul_projSpaceGen_pow_not_mem_succ hj₀
    (neg_ne_zero.mpr (eval_adamsOmittedPoly_ne_zero hk N j₀)) hdiff

/-- **Single-Factor Omission Sharpness Corollary ($k = 2$)**: omitting $j_0 \in \{0, \dots, N\}$ in
$\prod_{j \ne j_0} (\psi^2 - 2^j \cdot \mathrm{id})$ fails to annihilate $t^{j_0}$ in $R_N$. -/
theorem projSpace_adamsOmittedEnd_two_pow_ne_zero {N j₀ : ℕ} (hj₀ : j₀ ≤ N) :
    (projSpaceFiltration N).adamsOmittedEnd 2 N j₀ (projSpaceGen N ^ j₀) ≠ 0 :=
  projSpace_adamsOmittedEnd_pow_ne_zero hj₀ (le_refl 2)

end SharpnessCounterexamples

end PaperLib.KTheory.SpecialLambda.FilteredGamma
