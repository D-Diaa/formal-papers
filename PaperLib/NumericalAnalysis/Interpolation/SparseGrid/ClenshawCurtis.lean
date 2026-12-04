module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Finset.Range
public import Mathlib.Data.Finset.SDiff
public import Mathlib.RingTheory.Polynomial.Chebyshev

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Clenshaw–Curtis Chebyshev Extrema and Dyadic Nestedness

This module develops the one-dimensional Clenshaw–Curtis (Chebyshev–Lobatto) abscissa hierarchy on
`[-1, 1]`, its unconditional dyadic nestedness, its pairwise disjoint hierarchical surpluses, and
its affine pushforward onto arbitrary compact intervals `[a, b]`.

By adopting the singleton midpoint base level `ccNodes 0 = {0}` alongside the dyadic degree-`2 ^ l`
Chebyshev–Lobatto extrema `ccAbscissa (2 ^ l) k = -cos(π k / 2 ^ l)` (`0 ≤ k ≤ 2 ^ l`) for
`l ≥ 1`, every level set `ccNodes l` has cardinality `ccOrder l` (`1` at `l = 0` and `2 ^ l + 1`
for `l ≥ 1`) and satisfies strict nestedness `ccNodes l ⊂ ccNodes (l + 1)` for all `l : ℕ`. The
resulting hierarchical surpluses `ccSurplus l` partition `ccNodes L` with exact cardinalities `1`,
`2`, and `2 ^ (l - 1)` (`l ≥ 2`), providing the canonical univariate foundation for
multidimensional Smolyak sparse grid collocation.

## Main declarations

* `PaperLib.SmolyakCollocation.ccOrder`: one-dimensional dyadic Clenshaw–Curtis node count (`1` for
  `l = 0` and `2 ^ l + 1` for `l ≥ 1`), with `PaperLib.SmolyakCollocation.ccOrder_pos` and
  `PaperLib.SmolyakCollocation.ccOrder_strictMono`.
* `PaperLib.SmolyakCollocation.ccAbscissa`: Clenshaw–Curtis abscissa `-cos(π k / n)` (`0` at
  `n = 0`), with boundary/midpoint evaluations, reflection symmetry
  `PaperLib.SmolyakCollocation.ccAbscissa_sub`, strict monotonicity
  `PaperLib.SmolyakCollocation.ccAbscissa_strictMonoOn`, injectivity
  `PaperLib.SmolyakCollocation.ccAbscissa_injOn`, and dyadic index doubling
  `PaperLib.SmolyakCollocation.ccAbscissa_mul_two`.
* `PaperLib.SmolyakCollocation.eval_chebyshevT_ccAbscissa`,
  `PaperLib.SmolyakCollocation.abs_eval_chebyshevT_ccAbscissa`: alternating Chebyshev polynomial
  extremum identities `T_n(x_{n, k}) = (-1)^{n - k}` and `|T_n(x_{n, k})| = 1`.
* `PaperLib.SmolyakCollocation.ccNodes`: dyadic level-`l` Clenshaw–Curtis node finset on `[-1, 1]`,
  with exact cardinality `PaperLib.SmolyakCollocation.card_ccNodes`, localization
  `PaperLib.SmolyakCollocation.ccNodes_subset_Icc`, strict nestedness
  `PaperLib.SmolyakCollocation.ccNodes_ssubset_succ`, and monotonicity
  `PaperLib.SmolyakCollocation.ccNodes_mono`.
* `PaperLib.SmolyakCollocation.ccSurplus`: level-`l` hierarchical surplus finset, with pairwise
  disjointness `PaperLib.SmolyakCollocation.disjoint_ccSurplus`, cumulative reconstruction
  `PaperLib.SmolyakCollocation.biUnion_ccSurplus`, odd-index characterization
  `PaperLib.SmolyakCollocation.ccSurplus_eq_image_odd`, and exact cardinalities
  `PaperLib.SmolyakCollocation.card_ccSurplus_zero`,
  `PaperLib.SmolyakCollocation.card_ccSurplus_one`,
  `PaperLib.SmolyakCollocation.card_ccSurplus_of_two_le`, and
  `PaperLib.SmolyakCollocation.card_ccSurplus`.
* `PaperLib.SmolyakCollocation.affineUnitToIcc`, `PaperLib.SmolyakCollocation.ccNodesIcc`: affine
  rescaling from `[-1, 1]` onto `[a, b]` preserving interval containment, exact cardinality, and
  nestedness.
* `PaperLib.SmolyakCollocation.ccNodes_one`, `PaperLib.SmolyakCollocation.ccNodes_two`,
  `PaperLib.SmolyakCollocation.ccSurplus_one`, `PaperLib.SmolyakCollocation.ccSurplus_two`:
  explicit low-level node and surplus evaluations.

## References

* C. W. Clenshaw and A. R. Curtis, *A method for numerical integration on an automatic computer*,
  Numerische Mathematik 2 (1960), 197–205. DOI: `10.1007/bf01386223`.
* P. J. Davis and P. Rabinowitz, *Methods of Numerical Integration*, Academic Press, 1984.
  DOI: `10.1016/c2013-0-10566-1`.
* E. Novak and K. Ritter, *High dimensional integration of smooth functions over cubes*,
  Numerische Mathematik 75 (1996), 79–97. DOI: `10.1007/s002110050231`.
* V. Barthelmann, E. Novak, and K. Ritter, *High dimensional polynomial interpolation on sparse
  grids*, Advances in Computational Mathematics 12 (2000), 273–288.
  DOI: `10.1023/a:1018977404843`.
* J. C. Mason and D. C. Handscomb, *Chebyshev Polynomials*, Chapman & Hall/CRC, Boca Raton, FL,
  2003. ISBN: `978-0-8493-0355-5`. DOI: `10.1201/9781420036114`.
* L. N. Trefethen, *Is Gauss Quadrature Better than Clenshaw–Curtis?*, SIAM Review 50 (2008),
  67–87. DOI: `10.1137/060659831`.
* L. N. Trefethen, *Approximation Theory and Approximation Practice*, SIAM, Philadelphia, PA,
  2013. ISBN: `978-1-61197-239-9`.
-/

public section

namespace PaperLib.SmolyakCollocation

/-! ### Dyadic Clenshaw–Curtis orders -/

/-- One-dimensional dyadic Clenshaw–Curtis node count at level `l`: `1` at level `0` and
`2 ^ l + 1` for `l ≥ 1`. -/
@[expose] def ccOrder (l : ℕ) : ℕ :=
  if l = 0 then 1 else 2 ^ l + 1

lemma ccOrder_def (l : ℕ) : ccOrder l = if l = 0 then 1 else 2 ^ l + 1 :=
  rfl

@[simp, grind =]
lemma ccOrder_zero : ccOrder 0 = 1 :=
  rfl

@[simp, grind =]
lemma ccOrder_succ (l : ℕ) : ccOrder (l + 1) = 2 ^ (l + 1) + 1 :=
  ite_eq_right (Nat.succ_ne_zero l)

lemma ccOrder_of_ne_zero {l : ℕ} (hl : l ≠ 0) : ccOrder l = 2 ^ l + 1 :=
  ite_eq_right hl

/-- Every Clenshaw–Curtis dyadic level order `ccOrder l` is strictly positive. -/
theorem ccOrder_pos (l : ℕ) : 0 < ccOrder l := by
  rcases l with _ | l
  · exact Nat.zero_lt_one
  · rw [ccOrder_succ]
    positivity

/-- The dyadic Clenshaw–Curtis node count `l ↦ ccOrder l` is strictly increasing. -/
theorem ccOrder_strictMono : StrictMono ccOrder := by
  intro l₁ l₂ h
  rcases l₁ with _ | l₁
  · rcases l₂ with _ | l₂
    · omega
    · rw [ccOrder_zero, ccOrder_succ]
      have hpow : 2 ≤ 2 ^ (l₂ + 1) := by
        simpa using Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : 1 ≤ l₂ + 1)
      omega
  · rcases l₂ with _ | l₂
    · omega
    · rw [ccOrder_succ, ccOrder_succ]
      have hpow : 2 ^ (l₁ + 1) < 2 ^ (l₂ + 1) :=
        Nat.pow_lt_pow_right (by omega : 1 < 2) h
      omega

/-- The dyadic Clenshaw–Curtis node count `l ↦ ccOrder l` is monotone. -/
theorem ccOrder_mono : Monotone ccOrder :=
  ccOrder_strictMono.monotone

/-! ### Clenshaw–Curtis abscissae and Chebyshev extrema -/

/-- The `k`-th Clenshaw–Curtis (Chebyshev–Lobatto) abscissa of polynomial degree `n` on `[-1, 1]`,
given by `-cos(π k / n)` for `n ≥ 1` and `0` at `n = 0`. -/
@[expose] noncomputable def ccAbscissa (n k : ℕ) : ℝ :=
  if n = 0 then 0 else -Real.cos (Real.pi * (k : ℝ) / (n : ℝ))

lemma ccAbscissa_def (n k : ℕ) :
    ccAbscissa n k = if n = 0 then 0 else -Real.cos (Real.pi * (k : ℝ) / (n : ℝ)) :=
  rfl

@[simp, grind =]
lemma ccAbscissa_zero_left (k : ℕ) : ccAbscissa 0 k = 0 :=
  rfl

lemma ccAbscissa_of_ne_zero {n : ℕ} (hn : n ≠ 0) (k : ℕ) :
    ccAbscissa n k = -Real.cos (Real.pi * (k : ℝ) / (n : ℝ)) :=
  ite_eq_right hn

/-- For `1 ≤ n`, the initial Clenshaw–Curtis abscissa `ccAbscissa n 0` equals `-1`. -/
@[simp]
theorem ccAbscissa_zero_right {n : ℕ} (hn : 1 ≤ n) : ccAbscissa n 0 = -1 := by
  rw [ccAbscissa_of_ne_zero (by omega)]
  simp

/-- For `1 ≤ n`, the terminal Clenshaw–Curtis abscissa `ccAbscissa n n` equals `1`. -/
@[simp]
theorem ccAbscissa_self {n : ℕ} (hn : 1 ≤ n) : ccAbscissa n n = 1 := by
  have hn0 : n ≠ 0 := by omega
  have hnr : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
  rw [ccAbscissa_of_ne_zero hn0, mul_div_cancel_right₀ Real.pi hnr, Real.cos_pi, neg_neg]

/-- Reflection symmetry of Clenshaw–Curtis abscissae: for `k ≤ n`,
`ccAbscissa n (n - k) = -ccAbscissa n k`. -/
theorem ccAbscissa_sub {n k : ℕ} (hk : k ≤ n) :
    ccAbscissa n (n - k) = -ccAbscissa n k := by
  by_cases hn : n = 0
  · subst hn
    simp
  · have hnr : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    rw [ccAbscissa_of_ne_zero hn, ccAbscissa_of_ne_zero hn, Nat.cast_sub hk]
    have hangle : Real.pi * ((n : ℝ) - (k : ℝ)) / (n : ℝ) =
        Real.pi - Real.pi * (k : ℝ) / (n : ℝ) := by
      field_simp
    rw [hangle, Real.cos_pi_sub, neg_neg]

/-- For `1 ≤ m`, the central Clenshaw–Curtis abscissa `ccAbscissa (2 * m) m` of even degree `2 * m`
equals `0`. -/
theorem ccAbscissa_midpoint {m : ℕ} (hm : 1 ≤ m) : ccAbscissa (2 * m) m = 0 := by
  have h2m : 2 * m ≠ 0 := by omega
  have hmr : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [ccAbscissa_of_ne_zero h2m]
  have hangle : Real.pi * (m : ℝ) / ((2 * m : ℕ) : ℝ) = Real.pi / 2 := by
    push_cast
    field_simp
  rw [hangle, Real.cos_pi_div_two, neg_zero]

/-- Every Clenshaw–Curtis abscissa `ccAbscissa n k` lies in `[-1, 1]`. -/
theorem ccAbscissa_mem_Icc (n k : ℕ) : ccAbscissa n k ∈ Set.Icc (-1 : ℝ) 1 := by
  by_cases hn : n = 0
  · subst hn
    simp
  · rw [ccAbscissa_of_ne_zero hn]
    exact ⟨by linarith [Real.cos_le_one (Real.pi * (k : ℝ) / (n : ℝ))],
      by linarith [Real.neg_one_le_cos (Real.pi * (k : ℝ) / (n : ℝ))]⟩

/-- Every Clenshaw–Curtis abscissa satisfies `|ccAbscissa n k| ≤ 1`. -/
theorem abs_ccAbscissa_le_one (n k : ℕ) : |ccAbscissa n k| ≤ 1 :=
  abs_le.mpr (ccAbscissa_mem_Icc n k)

/-- For `1 ≤ n`, the map `k ↦ ccAbscissa n k` is strictly increasing on `{k : ℕ | k ≤ n}`. -/
theorem ccAbscissa_strictMonoOn {n : ℕ} (hn : 1 ≤ n) :
    StrictMonoOn (ccAbscissa n) (Set.Iic n) := by
  have hn0 : n ≠ 0 := by omega
  have hnr_pos : (0 : ℝ) < (n : ℝ) := by positivity
  intro j hj k hk hjk
  rw [Set.mem_Iic] at hj hk
  rw [ccAbscissa_of_ne_zero hn0, ccAbscissa_of_ne_zero hn0, neg_lt_neg_iff]
  have hθj : Real.pi * (j : ℝ) / (n : ℝ) ∈ Set.Icc 0 Real.pi := by
    refine ⟨by positivity, (div_le_iff₀ hnr_pos).mpr ?_⟩
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hj) Real.pi_pos.le
  have hθk : Real.pi * (k : ℝ) / (n : ℝ) ∈ Set.Icc 0 Real.pi := by
    refine ⟨by positivity, (div_le_iff₀ hnr_pos).mpr ?_⟩
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hk) Real.pi_pos.le
  have hθlt : Real.pi * (j : ℝ) / (n : ℝ) < Real.pi * (k : ℝ) / (n : ℝ) := by
    apply div_lt_div_of_pos_right _ hnr_pos
    exact mul_lt_mul_of_pos_left (Nat.cast_lt.mpr hjk) Real.pi_pos
  exact Real.strictAntiOn_cos hθj hθk hθlt

/-- For `1 ≤ n`, the map `k ↦ ccAbscissa n k` is injective on `{k : ℕ | k ≤ n}`. -/
theorem ccAbscissa_injOn {n : ℕ} (hn : 1 ≤ n) : Set.InjOn (ccAbscissa n) (Set.Iic n) :=
  (ccAbscissa_strictMonoOn hn).injOn

/-- Dyadic index-doubling identity: `ccAbscissa (2 * n) (2 * k) = ccAbscissa n k`. -/
@[simp, grind =]
theorem ccAbscissa_mul_two (n k : ℕ) : ccAbscissa (2 * n) (2 * k) = ccAbscissa n k := by
  by_cases hn : n = 0
  · subst hn
    simp
  · have h2n : 2 * n ≠ 0 := by omega
    have hnr : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    rw [ccAbscissa_of_ne_zero h2n, ccAbscissa_of_ne_zero hn]
    congr 2
    push_cast
    field_simp

/-- Dyadic level-doubling identity:
`ccAbscissa (2 ^ (l + 1)) (2 * k) = ccAbscissa (2 ^ l) k`. -/
theorem ccAbscissa_pow_succ_mul_two (l k : ℕ) :
    ccAbscissa (2 ^ (l + 1)) (2 * k) = ccAbscissa (2 ^ l) k := by
  rw [pow_succ', ccAbscissa_mul_two]

/-- Alternating Chebyshev polynomial extremum identity: for `1 ≤ n` and `k ≤ n`, the `n`-th
Chebyshev polynomial of the first kind evaluates at `ccAbscissa n k` to `(-1) ^ (n - k)`. -/
theorem eval_chebyshevT_ccAbscissa {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n) :
    (Polynomial.Chebyshev.T ℝ n).eval (ccAbscissa n k) = (-1 : ℝ) ^ (n - k) := by
  have hn0 : n ≠ 0 := by omega
  have hnr : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
  have hcos : ccAbscissa n k = Real.cos (Real.pi * ((n - k : ℕ) : ℝ) / (n : ℝ)) := by
    have hsub := ccAbscissa_sub hk
    rw [ccAbscissa_of_ne_zero hn0] at hsub
    linarith
  rw [hcos, Polynomial.Chebyshev.T_real_cos]
  have hangle : (n : ℝ) * (Real.pi * ((n - k : ℕ) : ℝ) / (n : ℝ)) =
      ((n - k : ℕ) : ℝ) * Real.pi := by
    field_simp
  rw [Int.cast_natCast, hangle, Real.cos_nat_mul_pi]

/-- Unit modulus Chebyshev extremum property: for `1 ≤ n` and `k ≤ n`,
`|(T_n).eval (ccAbscissa n k)| = 1`. -/
theorem abs_eval_chebyshevT_ccAbscissa {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n) :
    |(Polynomial.Chebyshev.T ℝ n).eval (ccAbscissa n k)| = 1 := by
  rw [eval_chebyshevT_ccAbscissa hn hk, abs_pow, abs_neg, abs_one, one_pow]

/-! ### Clenshaw–Curtis dyadic node sets -/

/-- Level-`l` Clenshaw–Curtis node finset on `[-1, 1]`: `{0}` at `l = 0` and
`{ccAbscissa (2 ^ l) k | 0 ≤ k ≤ 2 ^ l}` for `l ≥ 1`. -/
@[expose] noncomputable def ccNodes (l : ℕ) : Finset ℝ :=
  if l = 0 then {0} else (Finset.range (2 ^ l + 1)).image (ccAbscissa (2 ^ l))

lemma ccNodes_def (l : ℕ) :
    ccNodes l = if l = 0 then {0} else (Finset.range (2 ^ l + 1)).image (ccAbscissa (2 ^ l)) :=
  rfl

@[simp, grind =]
lemma ccNodes_zero : ccNodes 0 = {0} :=
  rfl

lemma ccNodes_succ (l : ℕ) :
    ccNodes (l + 1) = (Finset.range (2 ^ (l + 1) + 1)).image (ccAbscissa (2 ^ (l + 1))) :=
  ite_eq_right (Nat.succ_ne_zero l)

lemma ccNodes_of_ne_zero {l : ℕ} (hl : l ≠ 0) :
    ccNodes l = (Finset.range (2 ^ l + 1)).image (ccAbscissa (2 ^ l)) :=
  ite_eq_right hl

/-- The level-`l` Clenshaw–Curtis node set has exact cardinality `ccOrder l`. -/
@[simp, grind =]
theorem card_ccNodes (l : ℕ) : (ccNodes l).card = ccOrder l := by
  rcases l with _ | l
  · simp
  · rw [ccNodes_succ, ccOrder_succ]
    have hinj : Set.InjOn (ccAbscissa (2 ^ (l + 1))) ↑(Finset.range (2 ^ (l + 1) + 1)) := by
      refine (ccAbscissa_injOn Nat.one_le_two_pow).mono ?_
      intro k hk
      simp only [Finset.coe_range, Set.mem_Iio] at hk
      exact Set.mem_Iic.mpr (by omega)
    rw [Finset.card_image_of_injOn hinj, Finset.card_range]

/-- Every Clenshaw–Curtis level node set `ccNodes l` is nonempty. -/
@[simp]
theorem ccNodes_nonempty (l : ℕ) : (ccNodes l).Nonempty := by
  rw [← Finset.card_pos, card_ccNodes]
  exact ccOrder_pos l

/-- Every node in `ccNodes l` belongs to the reference interval `[-1, 1]`. -/
theorem ccNodes_subset_Icc {l : ℕ} : ∀ x ∈ ccNodes l, x ∈ Set.Icc (-1 : ℝ) 1 := by
  intro x hx
  rcases l with _ | l
  · simp only [ccNodes_zero, Finset.mem_singleton] at hx
    subst hx
    exact ⟨by norm_num, by norm_num⟩
  · rw [ccNodes_succ, Finset.mem_image] at hx
    rcases hx with ⟨k, _, rfl⟩
    exact ccAbscissa_mem_Icc (2 ^ (l + 1)) k

/-- Any element of `ccNodes l` belongs to `[-1, 1]`. -/
theorem mem_Icc_of_mem_ccNodes {l : ℕ} {x : ℝ} (hx : x ∈ ccNodes l) :
    x ∈ Set.Icc (-1 : ℝ) 1 :=
  ccNodes_subset_Icc x hx

/-- The midpoint `0` belongs to `ccNodes l` at every level `l : ℕ`. -/
@[simp]
theorem zero_mem_ccNodes (l : ℕ) : (0 : ℝ) ∈ ccNodes l := by
  rcases l with _ | l
  · simp
  · rw [ccNodes_succ, Finset.mem_image]
    refine ⟨2 ^ l, Finset.mem_range.mpr ?_, ?_⟩
    · have hpow : 1 ≤ 2 ^ l := Nat.one_le_two_pow
      have hsucc : 2 ^ (l + 1) = 2 * 2 ^ l := pow_succ' 2 l
      omega
    · rw [pow_succ', ccAbscissa_midpoint Nat.one_le_two_pow]

/-- The left endpoint `-1` belongs to `ccNodes (l + 1)` for every `l : ℕ`. -/
@[simp]
theorem neg_one_mem_ccNodes_succ (l : ℕ) : (-1 : ℝ) ∈ ccNodes (l + 1) := by
  rw [ccNodes_succ, Finset.mem_image]
  exact ⟨0, Finset.mem_range.mpr (by positivity), ccAbscissa_zero_right Nat.one_le_two_pow⟩

/-- The right endpoint `1` belongs to `ccNodes (l + 1)` for every `l : ℕ`. -/
@[simp]
theorem one_mem_ccNodes_succ (l : ℕ) : (1 : ℝ) ∈ ccNodes (l + 1) := by
  rw [ccNodes_succ, Finset.mem_image]
  exact ⟨2 ^ (l + 1), Finset.mem_range.mpr (Nat.lt_succ_self _),
    ccAbscissa_self Nat.one_le_two_pow⟩

/-- Reflection symmetry of `ccNodes l`: if `x ∈ ccNodes l`, then `-x ∈ ccNodes l`. -/
theorem neg_mem_ccNodes {l : ℕ} {x : ℝ} (hx : x ∈ ccNodes l) : -x ∈ ccNodes l := by
  rcases l with _ | l
  · simp only [ccNodes_zero, Finset.mem_singleton] at hx ⊢
    linarith
  · rw [ccNodes_succ, Finset.mem_image] at hx ⊢
    rcases hx with ⟨k, hk, rfl⟩
    rw [Finset.mem_range] at hk
    have hkle : k ≤ 2 ^ (l + 1) := by omega
    refine ⟨2 ^ (l + 1) - k, Finset.mem_range.mpr (by omega), ?_⟩
    exact ccAbscissa_sub hkle

/-! ### Unconditional nestedness and hierarchical surpluses -/

/-- Unconditional dyadic nestedness: `ccNodes l ⊆ ccNodes (l + 1)` for every `l : ℕ`. -/
theorem ccNodes_subset_succ (l : ℕ) : ccNodes l ⊆ ccNodes (l + 1) := by
  intro x hx
  rcases l with _ | l
  · simp only [ccNodes_zero, Finset.mem_singleton] at hx
    subst hx
    exact zero_mem_ccNodes 1
  · rw [ccNodes_succ, Finset.mem_image] at hx ⊢
    rcases hx with ⟨k, hk, rfl⟩
    rw [Finset.mem_range] at hk
    refine ⟨2 * k, Finset.mem_range.mpr ?_, ccAbscissa_pow_succ_mul_two (l + 1) k⟩
    have hsucc : 2 ^ (l + 2) = 2 * 2 ^ (l + 1) := pow_succ' 2 (l + 1)
    omega

/-- Monotonicity of Clenshaw–Curtis node sets across levels: `l₁ ≤ l₂ → ccNodes l₁ ⊆ ccNodes l₂`. -/
theorem ccNodes_mono : Monotone ccNodes :=
  monotone_nat_of_le_succ ccNodes_subset_succ

/-- Strict dyadic nestedness: `ccNodes l ⊂ ccNodes (l + 1)` for every `l : ℕ`. -/
theorem ccNodes_ssubset_succ (l : ℕ) : ccNodes l ⊂ ccNodes (l + 1) := by
  refine ssubset_of_subset_of_ne (ccNodes_subset_succ l) ?_
  intro hEq
  have hcard := congrArg Finset.card hEq
  rw [card_ccNodes, card_ccNodes] at hcard
  exact (ccOrder_strictMono (Nat.lt_succ_self l)).ne hcard

/-- Strict monotonicity of Clenshaw–Curtis node sets across levels. -/
theorem ccNodes_strictMono : StrictMono ccNodes :=
  strictMono_nat_of_lt_succ ccNodes_ssubset_succ

/-- Level-`l` Clenshaw–Curtis hierarchical surplus finset: `ccNodes 0` at `l = 0` and
`ccNodes l \ ccNodes (l - 1)` for `l ≥ 1`. -/
@[expose] noncomputable def ccSurplus (l : ℕ) : Finset ℝ :=
  if l = 0 then ccNodes 0 else ccNodes l \ ccNodes (l - 1)

lemma ccSurplus_def (l : ℕ) :
    ccSurplus l = if l = 0 then ccNodes 0 else ccNodes l \ ccNodes (l - 1) :=
  rfl

@[simp, grind =]
lemma ccSurplus_zero : ccSurplus 0 = {0} :=
  rfl

lemma ccSurplus_succ (l : ℕ) : ccSurplus (l + 1) = ccNodes (l + 1) \ ccNodes l :=
  rfl

lemma ccSurplus_subset_ccNodes (l : ℕ) : ccSurplus l ⊆ ccNodes l := by
  rcases l with _ | l
  · exact Finset.Subset.refl _
  · exact Finset.sdiff_subset

/-- Pairwise disjointness of Clenshaw–Curtis hierarchical surpluses across distinct levels. -/
theorem disjoint_ccSurplus {l₁ l₂ : ℕ} (h : l₁ ≠ l₂) :
    Disjoint (ccSurplus l₁) (ccSurplus l₂) := by
  have aux : ∀ {a b : ℕ}, a < b → Disjoint (ccSurplus a) (ccSurplus b) := by
    intro a b hab
    rcases b with _ | m
    · omega
    · rw [ccSurplus_succ]
      have hsub : ccSurplus a ⊆ ccNodes m :=
        (ccSurplus_subset_ccNodes a).trans (ccNodes_mono (by omega))
      exact Disjoint.mono_left hsub Finset.disjoint_sdiff
  rcases Nat.lt_or_gt_of_ne h with hlt | hgt
  · exact aux hlt
  · exact (aux hgt).symm

/-- The cumulative disjoint union of `ccSurplus 0, ..., ccSurplus L` reconstructs `ccNodes L`. -/
theorem biUnion_ccSurplus (L : ℕ) :
    (Finset.range (L + 1)).biUnion ccSurplus = ccNodes L := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Finset.range_add_one, Finset.biUnion_insert, ih, ccSurplus_succ]
    exact Finset.sdiff_union_of_subset (ccNodes_subset_succ L)

/-- Odd-index characterization of Clenshaw–Curtis surpluses for `2 ≤ l`: `ccSurplus l` consists
precisely of the odd-indexed abscissae `ccAbscissa (2 ^ l) (2 * j + 1)` for
`0 ≤ j < 2 ^ (l - 1)`. -/
theorem ccSurplus_eq_image_odd {l : ℕ} (hl : 2 ≤ l) :
    ccSurplus l =
      (Finset.range (2 ^ (l - 1))).image (fun j ↦ ccAbscissa (2 ^ l) (2 * j + 1)) := by
  obtain ⟨m, rfl⟩ : ∃ m, l = m + 2 := ⟨l - 2, by omega⟩
  have hsub : m + 2 - 1 = m + 1 := by omega
  rw [hsub]
  ext x
  rw [ccSurplus_succ, Finset.mem_sdiff, ccNodes_succ, ccNodes_succ]
  simp only [Finset.mem_image, Finset.mem_range]
  have hpow : 2 ^ (m + 2) = 2 * 2 ^ (m + 1) := pow_succ' 2 (m + 1)
  have hinj := ccAbscissa_injOn (n := 2 ^ (m + 2)) Nat.one_le_two_pow
  constructor
  · rintro ⟨⟨k, hk, rfl⟩, hnot⟩
    rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩
    · exfalso
      apply hnot
      refine ⟨j, by omega, ?_⟩
      exact (ccAbscissa_pow_succ_mul_two (m + 1) j).symm
    · exact ⟨j, by omega, rfl⟩
  · rintro ⟨j, hj, rfl⟩
    refine ⟨⟨2 * j + 1, by omega, rfl⟩, ?_⟩
    rintro ⟨i, hi, heq⟩
    have heq' : ccAbscissa (2 ^ (m + 2)) (2 * i) = ccAbscissa (2 ^ (m + 2)) (2 * j + 1) := by
      rw [ccAbscissa_pow_succ_mul_two (m + 1) i]
      exact heq
    have hidx : 2 * i = 2 * j + 1 :=
      hinj (Set.mem_Iic.mpr (by omega)) (Set.mem_Iic.mpr (by omega)) heq'
    omega

/-- Level-`0` Clenshaw–Curtis surplus cardinality: `(ccSurplus 0).card = 1`. -/
theorem card_ccSurplus_zero : (ccSurplus 0).card = 1 := by
  simp

/-- Level-`1` Clenshaw–Curtis surplus cardinality: `(ccSurplus 1).card = 2`. -/
theorem card_ccSurplus_one : (ccSurplus 1).card = 2 := by
  rw [ccSurplus_succ, Finset.card_sdiff_of_subset (ccNodes_subset_succ 0),
    card_ccNodes, card_ccNodes]
  decide

/-- Higher-level Clenshaw–Curtis surplus cardinality: for `2 ≤ l`,
`(ccSurplus l).card = 2 ^ (l - 1)`. -/
theorem card_ccSurplus_of_two_le {l : ℕ} (hl : 2 ≤ l) :
    (ccSurplus l).card = 2 ^ (l - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, l = m + 2 := ⟨l - 2, by omega⟩
  have hsub : m + 2 - 1 = m + 1 := by omega
  rw [hsub, ccSurplus_succ, Finset.card_sdiff_of_subset (ccNodes_subset_succ (m + 1)),
    card_ccNodes, card_ccNodes, ccOrder_succ, ccOrder_succ]
  have hpow : 2 ^ (m + 2) = 2 * 2 ^ (m + 1) := pow_succ' 2 (m + 1)
  omega

/-- Closed-form cardinality of the level-`l` Clenshaw–Curtis hierarchical surplus for all
`l : ℕ`. -/
@[simp, grind =]
theorem card_ccSurplus (l : ℕ) :
    (ccSurplus l).card = if l = 0 then 1 else if l = 1 then 2 else 2 ^ (l - 1) := by
  rcases l with _ | _ | m
  · simp
  · exact card_ccSurplus_one
  · have h : m + 2 ≠ 0 ∧ m + 2 ≠ 1 := by omega
    rw [ite_eq_right h.1, ite_eq_right h.2]
    exact card_ccSurplus_of_two_le (by omega)

/-! ### Affine rescaling onto `[a, b]` -/

/-- Canonical orientation-preserving affine bijection (when `a < b`) mapping `[-1, 1]` onto
`[a, b]`: `t ↦ (a + b) / 2 + ((b - a) / 2) * t`. -/
@[expose] noncomputable def affineUnitToIcc (a b t : ℝ) : ℝ :=
  (a + b) / 2 + ((b - a) / 2) * t

lemma affineUnitToIcc_def (a b t : ℝ) :
    affineUnitToIcc a b t = (a + b) / 2 + ((b - a) / 2) * t :=
  rfl

@[simp, grind =]
lemma affineUnitToIcc_neg_one (a b : ℝ) : affineUnitToIcc a b (-1) = a := by
  rw [affineUnitToIcc_def]
  ring

@[simp, grind =]
lemma affineUnitToIcc_zero (a b : ℝ) : affineUnitToIcc a b 0 = (a + b) / 2 := by
  rw [affineUnitToIcc_def]
  ring

@[simp, grind =]
lemma affineUnitToIcc_one (a b : ℝ) : affineUnitToIcc a b 1 = b := by
  rw [affineUnitToIcc_def]
  ring

@[simp, grind =]
lemma affineUnitToIcc_neg_one_one (t : ℝ) : affineUnitToIcc (-1) 1 t = t := by
  rw [affineUnitToIcc_def]
  ring

/-- When `a < b`, the affine rescaling map `affineUnitToIcc a b` is strictly increasing. -/
theorem affineUnitToIcc_strictMono {a b : ℝ} (hab : a < b) :
    StrictMono (affineUnitToIcc a b) := by
  intro t₁ t₂ ht
  rw [affineUnitToIcc_def, affineUnitToIcc_def]
  nlinarith

/-- Whenever `a ≠ b`, the affine rescaling map `affineUnitToIcc a b` is injective. -/
theorem affineUnitToIcc_injective {a b : ℝ} (hab : a ≠ b) :
    Function.Injective (affineUnitToIcc a b) := by
  intro t₁ t₂ h
  rw [affineUnitToIcc_def, affineUnitToIcc_def] at h
  have hsub : (b - a) / 2 ≠ 0 := by
    intro h0
    apply hab
    linarith
  exact mul_left_cancel₀ hsub (by linarith)

/-- When `a ≤ b`, `affineUnitToIcc a b` maps `[-1, 1]` into `[a, b]`. -/
theorem affineUnitToIcc_mem_Icc {a b t : ℝ} (hab : a ≤ b) (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    affineUnitToIcc a b t ∈ Set.Icc a b := by
  rcases ht with ⟨ht1, ht2⟩
  rw [affineUnitToIcc_def]
  exact ⟨by nlinarith, by nlinarith⟩

/-- Level-`l` Clenshaw–Curtis node finset affinely rescaled onto `[a, b]`. -/
@[expose] noncomputable def ccNodesIcc (a b : ℝ) (l : ℕ) : Finset ℝ :=
  (ccNodes l).image (affineUnitToIcc a b)

lemma ccNodesIcc_def (a b : ℝ) (l : ℕ) :
    ccNodesIcc a b l = (ccNodes l).image (affineUnitToIcc a b) :=
  rfl

@[simp, grind =]
lemma ccNodesIcc_zero (a b : ℝ) : ccNodesIcc a b 0 = {(a + b) / 2} := by
  simp [ccNodesIcc_def]

@[simp, grind =]
lemma ccNodesIcc_neg_one_one (l : ℕ) : ccNodesIcc (-1) 1 l = ccNodes l := by
  ext x
  simp [ccNodesIcc_def]

/-- For `a ≤ b`, every rescaled Clenshaw–Curtis node in `ccNodesIcc a b l` lies in `[a, b]`. -/
theorem ccNodesIcc_subset_Icc {a b : ℝ} (hab : a ≤ b) {l : ℕ} :
    ∀ x ∈ ccNodesIcc a b l, x ∈ Set.Icc a b := by
  intro x hx
  rw [ccNodesIcc_def, Finset.mem_image] at hx
  rcases hx with ⟨t, ht, rfl⟩
  exact affineUnitToIcc_mem_Icc hab (ccNodes_subset_Icc t ht)

/-- For `a ≤ b`, any element of `ccNodesIcc a b l` belongs to `[a, b]`. -/
theorem mem_Icc_of_mem_ccNodesIcc {a b : ℝ} (hab : a ≤ b) {l : ℕ} {x : ℝ}
    (hx : x ∈ ccNodesIcc a b l) : x ∈ Set.Icc a b :=
  ccNodesIcc_subset_Icc hab x hx

/-- For `a < b`, the rescaled Clenshaw–Curtis node set `ccNodesIcc a b l` has exact cardinality
`ccOrder l`. -/
theorem card_ccNodesIcc {a b : ℝ} (hab : a < b) (l : ℕ) :
    (ccNodesIcc a b l).card = ccOrder l := by
  rw [ccNodesIcc_def, Finset.card_image_of_injective _ (affineUnitToIcc_strictMono hab).injective,
    card_ccNodes]

/-- Monotonicity (nestedness) of the rescaled Clenshaw–Curtis node sets `ccNodesIcc a b`. -/
theorem ccNodesIcc_mono (a b : ℝ) : Monotone (ccNodesIcc a b) := by
  intro l₁ l₂ h
  exact Finset.image_mono _ (ccNodes_mono h)

/-- For `a < b`, the rescaled Clenshaw–Curtis node sets satisfy strict nestedness
`ccNodesIcc a b l ⊂ ccNodesIcc a b (l + 1)`. -/
theorem ccNodesIcc_ssubset_succ {a b : ℝ} (hab : a < b) (l : ℕ) :
    ccNodesIcc a b l ⊂ ccNodesIcc a b (l + 1) := by
  refine ssubset_of_subset_of_ne (ccNodesIcc_mono a b (Nat.le_succ l)) ?_
  intro hEq
  have hcard := congrArg Finset.card hEq
  rw [card_ccNodesIcc hab, card_ccNodesIcc hab] at hcard
  exact (ccOrder_strictMono (Nat.lt_succ_self l)).ne hcard

/-! ### Explicit low-level evaluations (`l = 0, 1, 2`) -/

/-- Level-`0` Clenshaw–Curtis node count: `(ccNodes 0).card = 1`. -/
theorem card_ccNodes_zero : (ccNodes 0).card = 1 := by
  simp

/-- Level-`1` Clenshaw–Curtis node count: `(ccNodes 1).card = 3`. -/
theorem card_ccNodes_one : (ccNodes 1).card = 3 := by
  rw [card_ccNodes]
  decide

/-- Level-`2` Clenshaw–Curtis node count: `(ccNodes 2).card = 5`. -/
theorem card_ccNodes_two : (ccNodes 2).card = 5 := by
  rw [card_ccNodes]
  decide

/-- Explicit level-`1` Clenshaw–Curtis node set: `ccNodes 1 = {-1, 0, 1}`. -/
theorem ccNodes_one : ccNodes 1 = {-1, 0, 1} := by
  rw [ccNodes_succ]
  have hr : Finset.range (2 ^ (0 + 1) + 1) = {0, 1, 2} := by decide
  rw [hr]
  simp only [Finset.image_insert, Finset.image_singleton, Nat.zero_add, pow_one]
  have h0 : ccAbscissa 2 0 = -1 := ccAbscissa_zero_right (by omega)
  have h1 : ccAbscissa 2 1 = 0 := ccAbscissa_midpoint (m := 1) (by omega)
  have h2 : ccAbscissa 2 2 = 1 := ccAbscissa_self (by omega)
  rw [h0, h1, h2]

/-- Explicit level-`1` Clenshaw–Curtis hierarchical surplus: `ccSurplus 1 = {-1, 1}`. -/
theorem ccSurplus_one : ccSurplus 1 = {-1, 1} := by
  ext x
  rw [ccSurplus_succ, Finset.mem_sdiff, ccNodes_one, ccNodes_zero]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨rfl | rfl | rfl, hx0⟩
    · exact Or.inl rfl
    · exact False.elim (hx0 rfl)
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨Or.inl rfl, by norm_num⟩
    · exact ⟨Or.inr (Or.inr rfl), by norm_num⟩

private lemma ccAbscissa_four_one : ccAbscissa 4 1 = -Real.sqrt 2 / 2 := by
  rw [ccAbscissa_of_ne_zero (by omega)]
  push_cast
  have ha : Real.pi * 1 / 4 = Real.pi / 4 := by ring
  rw [ha, Real.cos_pi_div_four]
  ring

private lemma ccAbscissa_four_three : ccAbscissa 4 3 = Real.sqrt 2 / 2 := by
  have hsub := ccAbscissa_sub (n := 4) (k := 1) (by omega)
  linarith [ccAbscissa_four_one]

/-- Explicit level-`2` Clenshaw–Curtis node set:
`ccNodes 2 = {-1, -√2 / 2, 0, √2 / 2, 1}`. -/
theorem ccNodes_two :
    ccNodes 2 = {-1, -Real.sqrt 2 / 2, 0, Real.sqrt 2 / 2, 1} := by
  rw [ccNodes_succ]
  have hr : Finset.range (2 ^ (1 + 1) + 1) = {0, 1, 2, 3, 4} := by decide
  rw [hr]
  have hp : (2 : ℕ) ^ (1 + 1) = 4 := by decide
  rw [hp]
  simp only [Finset.image_insert, Finset.image_singleton]
  have h0 : ccAbscissa 4 0 = -1 := ccAbscissa_zero_right (by omega)
  have h2 : ccAbscissa 4 2 = 0 := ccAbscissa_midpoint (m := 2) (by omega)
  have h4 : ccAbscissa 4 4 = 1 := ccAbscissa_self (by omega)
  rw [h0, ccAbscissa_four_one, h2, ccAbscissa_four_three, h4]

/-- Explicit level-`2` Clenshaw–Curtis hierarchical surplus:
`ccSurplus 2 = {-√2 / 2, √2 / 2}`. -/
theorem ccSurplus_two : ccSurplus 2 = {-Real.sqrt 2 / 2, Real.sqrt 2 / 2} := by
  rw [ccSurplus_eq_image_odd (by omega)]
  have hr : Finset.range (2 ^ (2 - 1)) = {0, 1} := by decide
  rw [hr]
  simp only [Finset.image_insert, Finset.image_singleton]
  have hp : (2 : ℕ) ^ 2 = 4 := by decide
  rw [hp, ccAbscissa_four_one, ccAbscissa_four_three]

end PaperLib.SmolyakCollocation
