module

public import Mathlib.Combinatorics.Additive.AP.Three.Behrend
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.ZMod.Basic

/-!
# Convex-Shell Progression-Free Sets and Cyclic Behrend Embeddings

This module develops the discrete Euclidean sphere mechanism of F. A. Behrend (1946),
its base-`(2 * d - 1)` no-carry digit encoding into initial integer intervals, the sharp
modular wrap-around avoidance transfer between `Finset.range N` and cyclic groups `ZMod M`,
Behrend's quasi-polynomial density lower bound on `ZMod M`, and the asymptotic comparison
between matched-order cyclic groups `ZMod (m ^ n)` and exponential product constructions
in `(ZMod m) ^ n`.

## Mathematical overview

1. **Discrete Euclidean shells and strict convexity**: On the `k`-dimensional integer box
   `gridBox k d = {0, ..., d - 1}^k`, the discrete sphere `sphereBox k d r` consists of all
   points `x` with `∑ i, (x i)^2 = r`. By the integer parallelogram identity
   `∑ i, (x_i + z_i)^2 + ∑ i, (x_i - z_i)^2 = 2 * (∑ i, x_i^2 + ∑ i, z_i^2)`, any solution
   to `x + z = y + y` on `sphereBox k d r` forces `∑ i, (x_i - z_i)^2 = 0`, hence `x = z = y`.
   Pigeonhole averaging over the `k * (d - 1)^2 + 1` possible squared radii selects a shell of
   cardinality at least `d^k / (k * (d - 1)^2 + 1)`.
2. **Positional base-`B` no-carry encoding**: For `2 * d - 1 ≤ B`, the map
   `baseEncode B x = ∑ i, x i * B^i` is additive, strictly bounded by `B^k` on `sphereBox k d r`,
   and injective on `{0, ..., 2 * d - 2}^k`. Consequently, sums `a + c = b + b` among encoded
   shell elements incur no base-`B` carries, mapping `sphereBox k d r` injectively to a
   `ThreeAPFree` subset of `Finset.range (B ^ k)`.
3. **No-carry cyclic transfer and bilateral Roth sandwich**: Defining `cyclicRothNumber M` as
   `addRothNumber (Finset.univ : Finset (ZMod M))`, whenever `2 * N ≤ M + 1` every `ThreeAPFree`
   subset `S ⊆ Finset.range N` embeds into `ZMod M` with preserved cardinality and no modular
   wrap-around on pairwise sums, while `ZMod.val` lifts any `ThreeAPFree` subset of `ZMod M`
   into `Finset.range M`, giving `rothNumberNat ((M + 1) / 2) ≤ cyclicRothNumber M`
   and `cyclicRothNumber M ≤ rothNumberNat M`.
4. **Cyclic Behrend bound and matched-order comparison**: Combining the cyclic transfer with
   `Behrend.roth_lower_bound` proves `(M / 2) * exp (-4 * √(log M)) ≤ cyclicRothNumber M` for
   `2 ≤ M`. Specializing to `M = m ^ n` (`3 ≤ m`, `1 ≤ n`) shows that `cyclicRothNumber (m ^ n)`
   strictly dominates `c ^ n` for every `0 < c < m` and all sufficiently large `n`, contrasting
   sharply with Meshulam's Fourier-analytic upper bound and exponential cap-set bounds on the
   matched-order product group `(ZMod m) ^ n`.
5. **Concrete witnesses and wrap-around sharpness**: Explicit shell evaluations (`sphereBox 2 2 1`,
   `sphereBox 2 3 5`, `sphereBox 3 2 1`), exact small-modulus values `cyclicRothNumber M` for
   `1 ≤ M ≤ 5`, and the `N = 4, M = 5` counterexample `wrapAroundSet = {0, 1, 3}` show that
   relaxing `2 * N ≤ M + 1` allows modular wrap-around (`1 + 0 ≡ 3 + 3 (mod 5)`) to create
   three-term arithmetic progressions.

All declarations in this module are proved under standard Lean axioms.

## Main declarations

* `gridBox`: The discrete cube `{0, ..., d - 1}^k` in `Fin k → ℕ`.
* `sphereBox`: The discrete Euclidean sphere `{x ∈ gridBox k d | ∑ i, x i ^ 2 = r}`.
* `parallelogram_sum_sq_int`: Integer coordinate sum-of-squares parallelogram identity.
* `threeAPFree_sphereBox`: Every discrete Euclidean shell `sphereBox k d r` is `ThreeAPFree`.
* `exists_large_sphereBox`: Pigeonhole shell achieving size `≥ d^k / (k * (d - 1)^2 + 1)`.
* `baseEncode`: Positional base-`B` polynomial evaluation `∑ i : Fin k, x i * B ^ (i : ℕ)`.
* `threeAPFree_image_baseEncode_sphereBox`: No-carry base-`B` image of `sphereBox` is `ThreeAPFree`.
* `cyclicRothNumber`: Maximal `ThreeAPFree` subset cardinality in `ZMod M`.
* `threeAPFree_image_natCast_zmod`: No-carry cyclic transfer from `Finset.range N` to `ZMod M`.
* `cyclicRothNumber_sandwich`: Bilateral comparison with `rothNumberNat ((M + 1) / 2)` and `M`.
* `behrend_cyclic_lower_bound`: Lower bound `(M / 2) * exp (-4 * √(log M)) ≤ cyclicRothNumber M`.
* `behrend_cyclic_prime_power_lower_bound`: Specialization to `ZMod (m ^ n)` (`3 ≤ m`, `1 ≤ n`).
* `exists_pow_lt_cyclicRothNumber`: Asymptotic dominance `c ^ n < cyclicRothNumber (m ^ n)`.
* `binaryCubeProduct`: No-carry binary product construction `{0, 1}^n` inside `(ZMod m)^n`.
* `wrapAroundSet`: `ThreeAPFree` set `{0, 1, 3} ⊆ Finset.range 4` failing in `ZMod 5`.

## Source correspondence

* F. A. Behrend (1946), *On sets of integers which contain no three terms in arithmetical
  progression*, Proc. Natl. Acad. Sci. USA 32, 331–332.
* R. Meshulam (1995), *On subsets of finite abelian groups with no 3-term arithmetic
  progressions*, J. Combin. Theory Ser. A 71, 168–170.
* J. Bourgain (1999), *On triples in arithmetic progression*, Geom. Funct. Anal. 9, 968–984.
* T. Tao and V. H. Vu (2006), *Additive Combinatorics*, Cambridge Univ. Press, Ch. 10.
-/

@[expose] public section

namespace MeshulamCapSet.BehrendCyclicShell

open Finset

/-!
### Section 1: Discrete Euclidean Shells and the Integer Parallelogram Mechanism
-/

/-- The discrete integer hypercube `{0, ..., d - 1}^k` realized as a `Finset` of coordinate
tuples `Fin k → ℕ`. -/
def gridBox (k d : ℕ) : Finset (Fin k → ℕ) :=
  Fintype.piFinset (fun _ : Fin k ↦ Finset.range d)

/-- Membership in `gridBox k d` holds if and only if every coordinate is strictly less than `d`. -/
@[scoped simp]
theorem mem_gridBox {k d : ℕ} {x : Fin k → ℕ} :
    x ∈ gridBox k d ↔ ∀ i : Fin k, x i < d := by
  simp only [gridBox, Fintype.mem_piFinset, Finset.mem_range]

/-- The cardinality of the discrete cube `gridBox k d` is `d ^ k`. -/
@[scoped simp]
theorem card_gridBox (k d : ℕ) :
    (gridBox k d).card = d ^ k := by
  simp only [gridBox, Fintype.card_piFinset, Finset.card_range, Finset.prod_const, Finset.card_fin]

/-- The zero vector belongs to `gridBox k (d + 1)` for all `k` and `d`. -/
theorem zero_mem_gridBox_succ (k d : ℕ) :
    (0 : Fin k → ℕ) ∈ gridBox k (d + 1) := by
  rw [mem_gridBox]
  intro i
  exact Nat.succ_pos d

/-- Concrete evaluation: the planar ternary box `gridBox 2 3` has `9` lattice points. -/
theorem card_gridBox_two_three :
    (gridBox 2 3).card = 9 := by
  rw [card_gridBox]
  norm_num

/-- Our explicit `gridBox` coincides with `Behrend.box` from Mathlib. -/
theorem gridBox_eq_behrend_box (k d : ℕ) :
    gridBox k d = Behrend.box k d :=
  rfl

/-- The discrete Euclidean shell `{x ∈ {0, ..., d - 1}^k | ∑ i, (x i)^2 = r}` of squared
Euclidean radius `r` inside `gridBox k d`. -/
def sphereBox (k d r : ℕ) : Finset (Fin k → ℕ) :=
  (gridBox k d).filter (fun x ↦ ∑ i : Fin k, x i ^ 2 = r)

/-- Membership in `sphereBox k d r` characterizes bounded nonnegative coordinates with
squared Euclidean norm equal to `r`. -/
@[scoped simp]
theorem mem_sphereBox {k d r : ℕ} {x : Fin k → ℕ} :
    x ∈ sphereBox k d r ↔ (∀ i : Fin k, x i < d) ∧ ∑ i : Fin k, x i ^ 2 = r := by
  simp only [sphereBox, Finset.mem_filter, mem_gridBox]

/-- Every discrete shell `sphereBox k d r` is contained in `gridBox k d`. -/
theorem sphereBox_subset_gridBox (k d r : ℕ) :
    sphereBox k d r ⊆ gridBox k d :=
  Finset.filter_subset _ _

/-- Our explicit `sphereBox` coincides with `Behrend.sphere` from Mathlib. -/
theorem sphereBox_eq_behrend_sphere (k d r : ℕ) :
    sphereBox k d r = Behrend.sphere k d r :=
  rfl

/-- The zero tuple belongs to the radius-zero shell `sphereBox k (d + 1) 0`. -/
theorem zero_mem_sphereBox_zero (k d : ℕ) :
    (0 : Fin k → ℕ) ∈ sphereBox k (d + 1) 0 := by
  rw [mem_sphereBox]
  refine ⟨?_, ?_⟩
  · intro i
    exact Nat.succ_pos d
  · simp only [Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Finset.sum_const_zero]

/-- One-dimensional integer parallelogram identity `(a + c)^2 + (a - c)^2 = 2 * (a^2 + c^2)`. -/
private theorem parallelogram_sq_int (a c : ℤ) :
    (a + c) ^ 2 + (a - c) ^ 2 = 2 * (a ^ 2 + c ^ 2) := by
  ring

/-- Discrete Euclidean parallelogram identity over `Fin k → ℕ`: the sum of squared coordinate
sums and squared coordinate differences equals twice the sum of the two squared Euclidean norms. -/
theorem parallelogram_sum_sq_int {k : ℕ} (x z : Fin k → ℕ) :
    ∑ i : Fin k, ((x i : ℤ) + (z i : ℤ)) ^ 2 +
      ∑ i : Fin k, ((x i : ℤ) - (z i : ℤ)) ^ 2 =
    2 * (∑ i : Fin k, (x i : ℤ) ^ 2 + ∑ i : Fin k, (z i : ℤ) ^ 2) := by
  rw [← Finset.sum_add_distrib]
  rw [← Finset.sum_add_distrib]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  ring

/-- If a sum of integer squares over `Fin k` vanishes, then the underlying natural-number
coordinate tuples coincide. -/
theorem eq_of_sum_sq_sub_eq_zero {k : ℕ} {x z : Fin k → ℕ}
    (h : ∑ i : Fin k, ((x i : ℤ) - (z i : ℤ)) ^ 2 = 0) :
    x = z := by
  have hzero : ∀ i ∈ (Finset.univ : Finset (Fin k)), ((x i : ℤ) - (z i : ℤ)) ^ 2 = 0 := by
    refine (Finset.sum_eq_zero_iff_of_nonneg ?_).mp h
    intro i _
    exact sq_nonneg ((x i : ℤ) - (z i : ℤ))
  funext i
  have hi : ((x i : ℤ) - (z i : ℤ)) ^ 2 = 0 := hzero i (Finset.mem_univ i)
  have hsub : (x i : ℤ) - (z i : ℤ) = 0 := sq_eq_zero_iff.mp hi
  have hcast : (x i : ℤ) = (z i : ℤ) := sub_eq_zero.mp hsub
  exact Nat.cast_injective hcast

/-- If `x, y, z` lie on the same discrete sphere `sphereBox k d r` and satisfy the midpoint
relation `x + z = y + y` in `Fin k → ℕ`, then `∑ i, ((x i : ℤ) - (z i : ℤ))^2 = 0`. -/
theorem sum_sq_sub_eq_zero_of_mem_sphereBox {k d r : ℕ} {x y z : Fin k → ℕ}
    (hx : x ∈ sphereBox k d r) (hy : y ∈ sphereBox k d r) (hz : z ∈ sphereBox k d r)
    (hmid : x + z = y + y) :
    ∑ i : Fin k, ((x i : ℤ) - (z i : ℤ)) ^ 2 = 0 := by
  have hxr : ∑ i : Fin k, (x i : ℤ) ^ 2 = (r : ℤ) := by
    exact_mod_cast (mem_sphereBox.mp hx).2
  have hyr : ∑ i : Fin k, (y i : ℤ) ^ 2 = (r : ℤ) := by
    exact_mod_cast (mem_sphereBox.mp hy).2
  have hzr : ∑ i : Fin k, (z i : ℤ) ^ 2 = (r : ℤ) := by
    exact_mod_cast (mem_sphereBox.mp hz).2
  have hsum_mid : ∑ i : Fin k, ((x i : ℤ) + (z i : ℤ)) ^ 2 = 4 * (r : ℤ) := by
    have hcoord : ∀ i ∈ (Finset.univ : Finset (Fin k)),
        ((x i : ℤ) + (z i : ℤ)) ^ 2 = 4 * (y i : ℤ) ^ 2 := by
      intro i _
      have hi : x i + z i = y i + y i := congr_fun hmid i
      have hi_int : (x i : ℤ) + (z i : ℤ) = (y i : ℤ) + (y i : ℤ) := by
        exact_mod_cast hi
      rw [hi_int]
      ring
    rw [Finset.sum_congr rfl hcoord, ← Finset.mul_sum, hyr]
  have hpara := parallelogram_sum_sq_int x z
  linarith

/-- Strict convexity progression-freeness of discrete Euclidean shells (Behrend 1946):
for all `k, d, r : ℕ`, `sphereBox k d r` contains no nontrivial three-term arithmetic
progression in `Fin k → ℕ`. -/
theorem threeAPFree_sphereBox (k d r : ℕ) :
    ThreeAPFree (sphereBox k d r : Set (Fin k → ℕ)) := by
  intro x hx y hy z hz hmid
  have hdiff : ∑ i : Fin k, ((x i : ℤ) - (z i : ℤ)) ^ 2 = 0 :=
    sum_sq_sub_eq_zero_of_mem_sphereBox hx hy hz hmid
  have hxz : x = z := eq_of_sum_sq_sub_eq_zero hdiff
  subst hxz
  funext i
  have hi : x i + x i = y i + y i := congr_fun hmid i
  omega

/-- Every point `x ∈ gridBox k d` has squared Euclidean norm at most `k * (d - 1) ^ 2`. -/
theorem sum_sq_le_of_mem_gridBox {k d : ℕ} {x : Fin k → ℕ} (hx : x ∈ gridBox k d) :
    ∑ i : Fin k, x i ^ 2 ≤ k * (d - 1) ^ 2 := by
  rw [mem_gridBox] at hx
  have hcoord : ∀ i ∈ (Finset.univ : Finset (Fin k)), x i ^ 2 ≤ (d - 1) ^ 2 := by
    intro i _
    have hi : x i ≤ d - 1 := Nat.le_sub_one_of_lt (hx i)
    exact Nat.pow_le_pow_left hi 2
  calc
    ∑ i : Fin k, x i ^ 2 ≤ ∑ _i : Fin k, (d - 1) ^ 2 := Finset.sum_le_sum hcoord
    _ = k * (d - 1) ^ 2 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

/-- The discrete shells `sphereBox k d r` for `0 ≤ r ≤ k * (d - 1) ^ 2` partition `gridBox k d`,
so their cardinalities sum to `d ^ k`. -/
theorem sum_card_sphereBox_eq_pow (k d : ℕ) :
    ∑ r ∈ Finset.range (k * (d - 1) ^ 2 + 1), (sphereBox k d r).card = d ^ k := by
  have hmaps : ∀ x ∈ gridBox k d,
      (∑ i : Fin k, x i ^ 2) ∈ Finset.range (k * (d - 1) ^ 2 + 1) := by
    intro x hx
    rw [Finset.mem_range, Nat.lt_succ_iff]
    exact sum_sq_le_of_mem_gridBox hx
  have hpart := Finset.sum_card_fiberwise_eq_card_filter
    (s := gridBox k d)
    (t := Finset.range (k * (d - 1) ^ 2 + 1))
    (g := fun x : Fin k → ℕ ↦ ∑ i : Fin k, x i ^ 2)
  have hfilter :
      (gridBox k d).filter
        (fun x ↦ (∑ i : Fin k, x i ^ 2) ∈ Finset.range (k * (d - 1) ^ 2 + 1)) =
      gridBox k d := by
    rw [Finset.filter_eq_self]
    exact hmaps
  rw [hfilter, card_gridBox] at hpart
  exact hpart

/-- Exact natural-number pigeonhole shell selection: there exists a squared radius
`r ≤ k * (d - 1) ^ 2` whose shell `sphereBox k d r` satisfies
`d ^ k ≤ (k * (d - 1) ^ 2 + 1) * (sphereBox k d r).card`. -/
theorem exists_large_sphereBox_nat (k d : ℕ) :
    ∃ r ≤ k * (d - 1) ^ 2,
      d ^ k ≤ (k * (d - 1) ^ 2 + 1) * (sphereBox k d r).card := by
  let radii : Finset ℕ := Finset.range (k * (d - 1) ^ 2 + 1)
  have hne : radii.Nonempty := by
    refine ⟨0, ?_⟩
    simp only [radii, Finset.mem_range]
    omega
  obtain ⟨r, hr_mem, hr_max⟩ := Finset.exists_max_image radii (fun s ↦ (sphereBox k d s).card) hne
  have hr_le : r ≤ k * (d - 1) ^ 2 := by
    simp only [radii, Finset.mem_range, Nat.lt_succ_iff] at hr_mem
    exact hr_mem
  refine ⟨r, hr_le, ?_⟩
  rw [← sum_card_sphereBox_eq_pow k d]
  calc
    ∑ s ∈ radii, (sphereBox k d s).card ≤ ∑ _s ∈ radii, (sphereBox k d r).card :=
      Finset.sum_le_sum hr_max
    _ = (k * (d - 1) ^ 2 + 1) * (sphereBox k d r).card := by
      simp only [radii, Finset.sum_const, Finset.card_range, smul_eq_mul]

/-- Real-valued pigeonhole shell selection (Behrend 1946, Tao and Vu 2006, Ch. 10):
there exists a squared radius `r ≤ k * (d - 1) ^ 2` with
`(d ^ k : ℝ) ≤ ((k * (d - 1) ^ 2 + 1 : ℕ) : ℝ) * ((sphereBox k d r).card : ℝ)`. -/
theorem exists_large_sphereBox (k d : ℕ) :
    ∃ r ≤ k * (d - 1) ^ 2,
      (d ^ k : ℝ) ≤ ((k * (d - 1) ^ 2 + 1 : ℕ) : ℝ) * ((sphereBox k d r).card : ℝ) := by
  obtain ⟨r, hr_le, hcard⟩ := exists_large_sphereBox_nat k d
  refine ⟨r, hr_le, ?_⟩
  exact_mod_cast hcard

/-- Real-subtraction form of pigeonhole shell selection for `1 ≤ d`, expressing the number of
shells directly in terms of `((d : ℝ) - 1) ^ 2`. -/
theorem exists_large_sphereBox_of_one_le {k d : ℕ} (hd : 1 ≤ d) :
    ∃ r ≤ k * (d - 1) ^ 2,
      (d : ℝ) ^ k ≤ ((k : ℝ) * ((d : ℝ) - 1) ^ 2 + 1) * ((sphereBox k d r).card : ℝ) := by
  obtain ⟨r, hr_le, hcard⟩ := exists_large_sphereBox k d
  refine ⟨r, hr_le, ?_⟩
  have hcast_d : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
    simp only [Nat.cast_sub hd, Nat.cast_one]
  have hcast_rad :
      ((k * (d - 1) ^ 2 + 1 : ℕ) : ℝ) = (k : ℝ) * ((d : ℝ) - 1) ^ 2 + 1 := by
    push_cast [hcast_d]
    ring
  rw [← hcast_rad]
  exact hcard

/-!
### Section 2: Positional Base-`B` No-Carry Encoding into `ℕ`
-/

/-- Positional base-`B` digit evaluation `∑ i : Fin k, x i * B ^ (i : ℕ)`, sending a
`k`-tuple of nonnegative integers to a natural number. -/
def baseEncode {k : ℕ} (B : ℕ) (x : Fin k → ℕ) : ℕ :=
  ∑ i : Fin k, x i * B ^ (i : ℕ)

/-- Unfolding lemma for `baseEncode`. -/
theorem baseEncode_def {k : ℕ} (B : ℕ) (x : Fin k → ℕ) :
    baseEncode B x = ∑ i : Fin k, x i * B ^ (i : ℕ) :=
  rfl

/-- Our `baseEncode` agrees pointwise with `Behrend.map` from Mathlib. -/
theorem baseEncode_eq_behrend_map {k : ℕ} (B : ℕ) (x : Fin k → ℕ) :
    baseEncode B x = Behrend.map B x :=
  rfl

/-- Positional base-`B` encoding sends the zero tuple to `0`. -/
@[scoped simp]
theorem baseEncode_zero {k : ℕ} (B : ℕ) :
    baseEncode B (0 : Fin k → ℕ) = 0 := by
  simp only [baseEncode, Pi.zero_apply, zero_mul, Finset.sum_const_zero]

/-- Positional base-`B` encoding commutes with pointwise addition of tuples in `Fin k → ℕ`. -/
theorem baseEncode_add {k : ℕ} (B : ℕ) (x z : Fin k → ℕ) :
    baseEncode B (x + z) = baseEncode B x + baseEncode B z := by
  simp only [baseEncode, Pi.add_apply, add_mul, Finset.sum_add_distrib]

/-- Positional base-`B` encoding commutes with scalar multiplication by `c : ℕ`. -/
theorem baseEncode_nsmul {k : ℕ} (B c : ℕ) (x : Fin k → ℕ) :
    baseEncode B (c • x) = c * baseEncode B x := by
  simp only [baseEncode, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

/-- In dimension zero, `baseEncode B x = 0` for the unique empty tuple `x : Fin 0 → ℕ`. -/
@[scoped simp]
theorem baseEncode_fin_zero (B : ℕ) (x : Fin 0 → ℕ) :
    baseEncode B x = 0 := by
  simp only [baseEncode, Finset.univ_eq_empty, Finset.sum_empty]

/-- Horner step for `baseEncode` on `Fin (k + 1) → ℕ`: peeling off the least-significant
digit `x 0` leaves `B` times the encoding of `x ∘ Fin.succ`. -/
theorem baseEncode_succ {k : ℕ} (B : ℕ) (x : Fin (k + 1) → ℕ) :
    baseEncode B x = x 0 + B * baseEncode B (x ∘ Fin.succ) := by
  rw [baseEncode, Fin.sum_univ_succ, baseEncode, Finset.mul_sum]
  simp only [Fin.val_zero, pow_zero, mul_one]
  refine congrArg (x 0 + ·) (Finset.sum_congr rfl ?_)
  intro i _
  simp only [Fin.val_succ, pow_succ', Function.comp_apply]
  ring

/-- Monotonicity of `baseEncode B` with respect to the coordinatewise order on `Fin k → ℕ`. -/
theorem baseEncode_mono {k : ℕ} (B : ℕ) {x y : Fin k → ℕ} (hxy : ∀ i : Fin k, x i ≤ y i) :
    baseEncode B x ≤ baseEncode B y := by
  refine Finset.sum_le_sum ?_
  intro i _
  exact Nat.mul_le_mul_right (B ^ (i : ℕ)) (hxy i)

/-- Least-significant digit extraction: when `x 0 < B`, reducing `baseEncode B x` modulo `B`
recovers `x 0`. -/
theorem baseEncode_mod {k : ℕ} (B : ℕ) (x : Fin (k + 1) → ℕ) (hx0 : x 0 < B) :
    baseEncode B x % B = x 0 := by
  rw [baseEncode_succ, mul_comm B, Nat.add_mul_mod_self_right]
  exact Nat.mod_eq_of_lt hx0

/-- Quotient extraction: when `x 0 < B`, dividing `baseEncode B x` by `B` recovers the
encoding of the shifted tuple `x ∘ Fin.succ`. -/
theorem baseEncode_div {k : ℕ} (B : ℕ) (x : Fin (k + 1) → ℕ) (hx0 : x 0 < B) :
    baseEncode B x / B = baseEncode B (x ∘ Fin.succ) := by
  have hB : 0 < B := Nat.zero_lt_of_lt hx0
  rw [baseEncode_succ, mul_comm B, Nat.add_mul_div_right _ _ hB, Nat.div_eq_of_lt hx0, zero_add]

/-- Uniqueness of base-`B` representations: `baseEncode B` is injective on the set of tuples
whose coordinates are all strictly less than `B`. -/
theorem baseEncode_injOn_digits {k : ℕ} (B : ℕ) :
    Set.InjOn (baseEncode B) {x : Fin k → ℕ | ∀ i : Fin k, x i < B} := by
  induction k with
  | zero =>
    intro x _ y _ _
    exact Subsingleton.elim x y
  | succ m ih =>
    intro x hx y hy hEq
    have hx0 : x 0 < B := hx 0
    have hy0 : y 0 < B := hy 0
    have h0 : x 0 = y 0 := by
      rw [← baseEncode_mod B x hx0, ← baseEncode_mod B y hy0, hEq]
    have htail_eq : baseEncode B (x ∘ Fin.succ) = baseEncode B (y ∘ Fin.succ) := by
      rw [← baseEncode_div B x hx0, ← baseEncode_div B y hy0, hEq]
    have htail : x ∘ Fin.succ = y ∘ Fin.succ := by
      refine ih ?_ ?_ htail_eq
      · intro i
        exact hx i.succ
      · intro i
        exact hy i.succ
    funext i
    refine Fin.cases h0 ?_ i
    intro j
    exact congr_fun htail j

/-- For `2 * d - 1 ≤ B`, `baseEncode B` is injective on the sum-digit box
`{x : Fin k → ℕ | ∀ i, x i < 2 * d - 1}` where pairwise sums of `< d` coordinates live. -/
theorem baseEncode_injOn_two_mul_sub_one {k d B : ℕ} (hB : 2 * d - 1 ≤ B) :
    Set.InjOn (baseEncode B) {x : Fin k → ℕ | ∀ i : Fin k, x i < 2 * d - 1} := by
  refine (baseEncode_injOn_digits B).mono ?_
  intro x hx i
  exact lt_of_lt_of_le (hx i) hB

/-- Any `k`-tuple whose digits are strictly less than `B` has base-`B` value strictly less
than `B ^ k`. -/
theorem baseEncode_lt_pow_of_lt {k B : ℕ} {x : Fin k → ℕ} (hx : ∀ i : Fin k, x i < B) :
    baseEncode B x < B ^ k := by
  induction k with
  | zero =>
    simp only [baseEncode_fin_zero, pow_zero, zero_lt_one]
  | succ m ih =>
    rw [baseEncode_succ]
    have hx0 : x 0 + 1 ≤ B := hx 0
    have htail : baseEncode B (x ∘ Fin.succ) + 1 ≤ B ^ m := by
      refine ih ?_
      intro i
      exact hx i.succ
    calc
      x 0 + B * baseEncode B (x ∘ Fin.succ) < B + B * baseEncode B (x ∘ Fin.succ) := by
        omega
      _ = B * (baseEncode B (x ∘ Fin.succ) + 1) := by
        ring
      _ ≤ B * B ^ m := Nat.mul_le_mul_left B htail
      _ = B ^ (m + 1) := by
        rw [pow_succ']

/-- For `2 * d - 1 ≤ B`, every point `x ∈ gridBox k d` encodes to a natural number strictly
less than `B ^ k`. -/
theorem baseEncode_lt_pow_of_mem_gridBox {k d B : ℕ} (hB : 2 * d - 1 ≤ B)
    {x : Fin k → ℕ} (hx : x ∈ gridBox k d) :
    baseEncode B x < B ^ k := by
  rw [mem_gridBox] at hx
  refine baseEncode_lt_pow_of_lt ?_
  intro i
  have hxi : x i < d := hx i
  omega

/-- For `2 * d - 1 ≤ B`, every shell point `x ∈ sphereBox k d r` satisfies
`baseEncode B x < B ^ k`. -/
theorem baseEncode_lt_pow_of_mem_sphereBox {k d r B : ℕ} (hB : 2 * d - 1 ≤ B)
    {x : Fin k → ℕ} (hx : x ∈ sphereBox k d r) :
    baseEncode B x < B ^ k :=
  baseEncode_lt_pow_of_mem_gridBox hB (sphereBox_subset_gridBox k d r hx)

/-- For `2 * d - 1 ≤ B`, `baseEncode B` maps `sphereBox k d r` into `Finset.range (B ^ k)`. -/
theorem image_baseEncode_sphereBox_subset_range {k d r B : ℕ} (hB : 2 * d - 1 ≤ B) :
    (sphereBox k d r).image (baseEncode B) ⊆ Finset.range (B ^ k) := by
  intro n hn
  rw [Finset.mem_image] at hn
  obtain ⟨x, hx, rfl⟩ := hn
  rw [Finset.mem_range]
  exact baseEncode_lt_pow_of_mem_sphereBox hB hx

/-- For `2 * d - 1 ≤ B`, `baseEncode B` is injective on `sphereBox k d r`. -/
theorem baseEncode_injOn_sphereBox {k d r B : ℕ} (hB : 2 * d - 1 ≤ B) :
    Set.InjOn (baseEncode B) (sphereBox k d r : Set (Fin k → ℕ)) := by
  refine (baseEncode_injOn_digits B).mono ?_
  intro x hx i
  have hxi : x i < d := (mem_sphereBox.mp hx).1 i
  omega

/-- For `2 * d - 1 ≤ B`, encoding `sphereBox k d r` in base `B` preserves exact cardinality. -/
theorem card_image_baseEncode_sphereBox {k d r B : ℕ} (hB : 2 * d - 1 ≤ B) :
    ((sphereBox k d r).image (baseEncode B)).card = (sphereBox k d r).card :=
  Finset.card_image_of_injOn (baseEncode_injOn_sphereBox hB)

/-- No-carry progression-freeness of encoded discrete spheres: when `2 * d - 1 ≤ B`,
pairwise sums `a + c` and `b + b` of vectors in `sphereBox k d r` have all coordinates
`< 2 * d - 1 ≤ B`, so `baseEncode B` reflects `a + c = b + b` back to `Fin k → ℕ` and
maps `sphereBox k d r` to a `ThreeAPFree` subset of `ℕ`. -/
theorem threeAPFree_image_baseEncode_sphereBox {k d r B : ℕ} (hB : 2 * d - 1 ≤ B) :
    ThreeAPFree (((sphereBox k d r).image (baseEncode B) : Finset ℕ) : Set ℕ) := by
  intro u hu v hv w hw huvw
  rw [Finset.mem_coe, Finset.mem_image] at hu hv hw
  obtain ⟨a, ha, rfl⟩ := hu
  obtain ⟨b, hb, rfl⟩ := hv
  obtain ⟨c, hc, rfl⟩ := hw
  have hac_eq_bb : a + c = b + b := by
    refine baseEncode_injOn_two_mul_sub_one hB ?_ ?_ ?_
    · intro i
      have hai : a i < d := (mem_sphereBox.mp ha).1 i
      have hci : c i < d := (mem_sphereBox.mp hc).1 i
      change a i + c i < 2 * d - 1
      omega
    · intro i
      have hbi : b i < d := (mem_sphereBox.mp hb).1 i
      change b i + b i < 2 * d - 1
      omega
    · rw [baseEncode_add, baseEncode_add]
      exact huvw
  have hab : a = b := threeAPFree_sphereBox k d r ha hb hc hac_eq_bb
  rw [hab]

/-- For `2 * d - 1 ≤ B`, the size of any discrete shell `sphereBox k d r` is bounded above
by `rothNumberNat (B ^ k)`. -/
theorem card_sphereBox_le_rothNumberNat {k d r B : ℕ} (hB : 2 * d - 1 ≤ B) :
    (sphereBox k d r).card ≤ rothNumberNat (B ^ k) := by
  have hfree := threeAPFree_image_baseEncode_sphereBox (k := k) (d := d) (r := r) hB
  have hsub := image_baseEncode_sphereBox_subset_range (k := k) (d := d) (r := r) hB
  have hcard := card_image_baseEncode_sphereBox (k := k) (d := d) (r := r) hB
  refine ThreeAPFree.le_rothNumberNat ((sphereBox k d r).image (baseEncode B)) hfree ?_ hcard
  intro n hn
  exact Finset.mem_range.mp (hsub hn)

/-!
### Section 3: No-Carry Cyclic `ZMod M` Transfer and Bilateral Roth Sandwich
-/

/-- The cyclic Roth number of modulus `M` (`[NeZero M]`): the maximum cardinality of a
`ThreeAPFree` subset of the cyclic group `ZMod M`. -/
def cyclicRothNumber (M : ℕ) [NeZero M] : ℕ :=
  addRothNumber (Finset.univ : Finset (ZMod M))

/-- Unfolding lemma for `cyclicRothNumber`. -/
theorem cyclicRothNumber_def (M : ℕ) [NeZero M] :
    cyclicRothNumber M = addRothNumber (Finset.univ : Finset (ZMod M)) :=
  rfl

/-- Every `ThreeAPFree` subset of `ZMod M` has cardinality at most `cyclicRothNumber M`,
and `cyclicRothNumber M ≤ M`. -/
theorem cyclicRothNumber_le (M : ℕ) [NeZero M] :
    cyclicRothNumber M ≤ M := by
  calc
    cyclicRothNumber M ≤ (Finset.univ : Finset (ZMod M)).card :=
      addRothNumber_le (Finset.univ : Finset (ZMod M))
    _ = M := by
      rw [Finset.card_univ, ZMod.card]

/-- Attainment specification for `cyclicRothNumber M`: there exists a `ThreeAPFree` subset
`A : Finset (ZMod M)` of cardinality `cyclicRothNumber M`. -/
theorem cyclicRothNumber_spec (M : ℕ) [NeZero M] :
    ∃ A : Finset (ZMod M), A.card = cyclicRothNumber M ∧ ThreeAPFree (A : Set (ZMod M)) := by
  obtain ⟨A, _, hcard, hfree⟩ := addRothNumber_spec (Finset.univ : Finset (ZMod M))
  exact ⟨A, hcard, hfree⟩

/-- Any `ThreeAPFree` finset `A : Finset (ZMod M)` witnesses `A.card ≤ cyclicRothNumber M`. -/
theorem card_le_cyclicRothNumber {M : ℕ} [NeZero M] {A : Finset (ZMod M)}
    (hA : ThreeAPFree (A : Set (ZMod M))) :
    A.card ≤ cyclicRothNumber M :=
  hA.le_addRothNumber (Finset.subset_univ A)

/-- For every `M ≥ 1`, `1 ≤ cyclicRothNumber M` witnessed by `{0} ⊆ ZMod M`. -/
theorem one_le_cyclicRothNumber (M : ℕ) [NeZero M] :
    1 ≤ cyclicRothNumber M := by
  have hfree : ThreeAPFree (({0} : Finset (ZMod M)) : Set (ZMod M)) := by
    rw [Finset.coe_singleton]
    exact threeAPFree_singleton (0 : ZMod M)
  simpa only [Finset.card_singleton] using card_le_cyclicRothNumber hfree

/-- Natural casting `ℕ → ZMod M` is injective on `Finset.range N` whenever `N ≤ M`. -/
theorem natCast_injOn_of_subset_range {N M : ℕ} (hNM : N ≤ M)
    {S : Finset ℕ} (hS : S ⊆ Finset.range N) :
    Set.InjOn (Nat.cast : ℕ → ZMod M) (S : Set ℕ) := by
  intro a ha b hb hab
  have haM : a < M := lt_of_lt_of_le (Finset.mem_range.mp (hS ha)) hNM
  have hbM : b < M := lt_of_lt_of_le (Finset.mem_range.mp (hS hb)) hNM
  have hval : ZMod.val (a : ZMod M) = ZMod.val (b : ZMod M) := congrArg ZMod.val hab
  rw [ZMod.val_natCast_of_lt haM, ZMod.val_natCast_of_lt hbM] at hval
  exact hval

/-- Cardinality preservation under `Nat.cast : ℕ → ZMod M` on subsets `S ⊆ Finset.range N`
whenever `2 * N ≤ M + 1`. -/
theorem card_image_natCast_zmod {N M : ℕ} [NeZero M] (hNM : 2 * N ≤ M + 1)
    {S : Finset ℕ} (hS : S ⊆ Finset.range N) :
    (S.image (Nat.cast : ℕ → ZMod M)).card = S.card := by
  have hM_pos : 0 < M := NeZero.pos M
  exact Finset.card_image_of_injOn (natCast_injOn_of_subset_range (by omega) hS)

/-- No-Carry Cyclic Transfer Theorem: if `2 * N ≤ M + 1` and `S ⊆ Finset.range N` is
`ThreeAPFree` in `ℕ`, then `S.image (Nat.cast : ℕ → ZMod M)` is `ThreeAPFree` in `ZMod M`,
because pairwise sums of elements in `S` are strictly less than `2 * N - 1 ≤ M` and incur
zero modular wrap-around. -/
theorem threeAPFree_image_natCast_zmod {N M : ℕ} (hNM : 2 * N ≤ M + 1)
    {S : Finset ℕ} (hS : S ⊆ Finset.range N) (hFree : ThreeAPFree (S : Set ℕ)) :
    ThreeAPFree ((S.image (Nat.cast : ℕ → ZMod M) : Finset (ZMod M)) : Set (ZMod M)) := by
  intro u hu v hv w hw huvw
  rw [Finset.mem_coe, Finset.mem_image] at hu hv hw
  obtain ⟨a, ha, rfl⟩ := hu
  obtain ⟨b, hb, rfl⟩ := hv
  obtain ⟨c, hc, rfl⟩ := hw
  have haN : a < N := Finset.mem_range.mp (hS ha)
  have hbN : b < N := Finset.mem_range.mp (hS hb)
  have hcN : c < N := Finset.mem_range.mp (hS hc)
  have hcast : ((a + c : ℕ) : ZMod M) = ((b + b : ℕ) : ZMod M) := by
    push_cast
    exact huvw
  have hval : ZMod.val ((a + c : ℕ) : ZMod M) = ZMod.val ((b + b : ℕ) : ZMod M) :=
    congrArg ZMod.val hcast
  rw [ZMod.val_natCast_of_lt (by omega : a + c < M),
    ZMod.val_natCast_of_lt (by omega : b + b < M)] at hval
  rw [hFree ha hb hc hval]

/-- Combined No-Carry Cyclic Embedding Theorem: under `2 * N ≤ M + 1`, every `ThreeAPFree`
subset `S ⊆ Finset.range N` maps to a `ThreeAPFree` subset of `ZMod M` of exact size `S.card`. -/
theorem card_and_threeAPFree_image_natCast_zmod {N M : ℕ} [NeZero M] (hNM : 2 * N ≤ M + 1)
    {S : Finset ℕ} (hS : S ⊆ Finset.range N) (hFree : ThreeAPFree (S : Set ℕ)) :
    (S.image (Nat.cast : ℕ → ZMod M)).card = S.card ∧
      ThreeAPFree ((S.image (Nat.cast : ℕ → ZMod M) : Finset (ZMod M)) : Set (ZMod M)) :=
  ⟨card_image_natCast_zmod hNM hS, threeAPFree_image_natCast_zmod hNM hS hFree⟩

/-- Direct cyclic shell embedding: if `2 * d - 1 ≤ B` and `2 * B ^ k ≤ M + 1`, projecting
the base-`B` encoded shell `sphereBox k d r` into `ZMod M` yields a `ThreeAPFree` subset of
cardinality `(sphereBox k d r).card`, so `(sphereBox k d r).card ≤ cyclicRothNumber M`. -/
theorem card_sphereBox_le_cyclicRothNumber {k d r B M : ℕ} [NeZero M]
    (hB : 2 * d - 1 ≤ B) (hBM : 2 * B ^ k ≤ M + 1) :
    (sphereBox k d r).card ≤ cyclicRothNumber M := by
  let S : Finset ℕ := (sphereBox k d r).image (baseEncode B)
  have hsub : S ⊆ Finset.range (B ^ k) := image_baseEncode_sphereBox_subset_range hB
  have hfreeZ := threeAPFree_image_natCast_zmod hBM hsub (threeAPFree_image_baseEncode_sphereBox hB)
  have hcardZ : (S.image (Nat.cast : ℕ → ZMod M)).card = (sphereBox k d r).card := by
    rw [card_image_natCast_zmod hBM hsub]
    exact card_image_baseEncode_sphereBox hB
  rw [← hcardZ]
  exact card_le_cyclicRothNumber hfreeZ

/-- Lower transfer inequality: whenever `2 * N ≤ M + 1`, `rothNumberNat N ≤ cyclicRothNumber M`. -/
theorem rothNumberNat_le_cyclicRothNumber {N M : ℕ} [NeZero M] (hNM : 2 * N ≤ M + 1) :
    rothNumberNat N ≤ cyclicRothNumber M := by
  obtain ⟨S, hS, hcard, hFree⟩ := rothNumberNat_spec N
  have hfreeZ := threeAPFree_image_natCast_zmod hNM hS hFree
  have hcardZ := card_image_natCast_zmod hNM hS
  rw [← hcard, ← hcardZ]
  exact card_le_cyclicRothNumber hfreeZ

/-- Lower transfer under the even-friendly hypothesis `2 * N ≤ M`. -/
theorem rothNumberNat_le_cyclicRothNumber_of_two_mul_le {N M : ℕ} [NeZero M] (hNM : 2 * N ≤ M) :
    rothNumberNat N ≤ cyclicRothNumber M := by
  refine rothNumberNat_le_cyclicRothNumber ?_
  omega

/-- Sharp odd-modulus lower transfer: for all `N : ℕ`,
`rothNumberNat (N + 1) ≤ cyclicRothNumber (2 * N + 1)`. -/
theorem rothNumberNat_succ_le_cyclicRothNumber_odd (N : ℕ) :
    rothNumberNat (N + 1) ≤ cyclicRothNumber (2 * N + 1) := by
  refine rothNumberNat_le_cyclicRothNumber ?_
  omega

/-- Half-modulus lower transfer: for every `M : ℕ` with `[NeZero M]`,
`rothNumberNat ((M + 1) / 2) ≤ cyclicRothNumber M`. -/
theorem rothNumberNat_half_le_cyclicRothNumber (M : ℕ) [NeZero M] :
    rothNumberNat ((M + 1) / 2) ≤ cyclicRothNumber M := by
  refine rothNumberNat_le_cyclicRothNumber ?_
  exact Nat.mul_div_le (M + 1) 2

/-- Lifting a `ThreeAPFree` subset `A ⊆ ZMod M` into `Finset.range M` via canonical
representatives `ZMod.val : ZMod M → ℕ` preserves `ThreeAPFree`. -/
theorem threeAPFree_image_zmodVal {M : ℕ} [NeZero M] {A : Finset (ZMod M)}
    (hA : ThreeAPFree (A : Set (ZMod M))) :
    ThreeAPFree ((A.image ZMod.val : Finset ℕ) : Set ℕ) := by
  intro u hu v hv w hw huvw
  rw [Finset.mem_coe, Finset.mem_image] at hu hv hw
  obtain ⟨x, hx, rfl⟩ := hu
  obtain ⟨y, hy, rfl⟩ := hv
  obtain ⟨z, hz, rfl⟩ := hw
  have hcast : ((ZMod.val x + ZMod.val z : ℕ) : ZMod M) =
      ((ZMod.val y + ZMod.val y : ℕ) : ZMod M) :=
    congrArg (Nat.cast : ℕ → ZMod M) huvw
  simp only [Nat.cast_add, ZMod.natCast_zmod_val] at hcast
  have hxy : x = y := hA hx hy hz hcast
  rw [hxy]

/-- Lifting `A : Finset (ZMod M)` via `ZMod.val` lands inside `Finset.range M` with the same
cardinality as `A`. -/
theorem image_zmodVal_subset_range_and_card (M : ℕ) [NeZero M] (A : Finset (ZMod M)) :
    A.image ZMod.val ⊆ Finset.range M ∧ (A.image ZMod.val).card = A.card := by
  refine ⟨?_, Finset.card_image_of_injective A (ZMod.val_injective M)⟩
  intro n hn
  rw [Finset.mem_image] at hn
  obtain ⟨x, _, rfl⟩ := hn
  rw [Finset.mem_range]
  exact ZMod.val_lt x

/-- Upper transfer inequality: for every `M : ℕ` with `[NeZero M]`,
`cyclicRothNumber M ≤ rothNumberNat M`. -/
theorem cyclicRothNumber_le_rothNumberNat (M : ℕ) [NeZero M] :
    cyclicRothNumber M ≤ rothNumberNat M := by
  obtain ⟨A, hcard, hFree⟩ := cyclicRothNumber_spec M
  obtain ⟨hsub, hcard_val⟩ := image_zmodVal_subset_range_and_card M A
  have hfree_val := threeAPFree_image_zmodVal hFree
  refine ThreeAPFree.le_rothNumberNat (A.image ZMod.val) hfree_val ?_ (hcard_val.trans hcard)
  intro n hn
  exact Finset.mem_range.mp (hsub hn)

/-- Bilateral Roth-number sandwich between integer intervals and cyclic groups:
for every `M : ℕ` with `[NeZero M]`,
`rothNumberNat ((M + 1) / 2) ≤ cyclicRothNumber M ∧ cyclicRothNumber M ≤ rothNumberNat M`. -/
theorem cyclicRothNumber_sandwich (M : ℕ) [NeZero M] :
    rothNumberNat ((M + 1) / 2) ≤ cyclicRothNumber M ∧
      cyclicRothNumber M ≤ rothNumberNat M :=
  ⟨rothNumberNat_half_le_cyclicRothNumber M, cyclicRothNumber_le_rothNumberNat M⟩

/-!
### Section 4: Behrend's Cyclic Lower Bound and `ZMod (m ^ n)` vs `(ZMod m) ^ n` Comparison
-/

/-- Real comparison lemmas for `N = (M + 1) / 2` when `2 ≤ M`: we have `1 ≤ (M + 1) / 2`,
`(M : ℝ) / 2 ≤ ((M + 1) / 2 : ℝ)`, and `((M + 1) / 2 : ℝ) < (M : ℝ)`. -/
theorem half_succ_bounds_of_two_le {M : ℕ} (hM : 2 ≤ M) :
    1 ≤ (M + 1) / 2 ∧
      (M : ℝ) / 2 ≤ (((M + 1) / 2 : ℕ) : ℝ) ∧
      (((M + 1) / 2 : ℕ) : ℝ) < (M : ℝ) := by
  have h1 : 1 ≤ (M + 1) / 2 := by
    omega
  have h2_nat : M ≤ 2 * ((M + 1) / 2) := by
    omega
  have h3_nat : (M + 1) / 2 < M := by
    omega
  have h2_real : (M : ℝ) ≤ 2 * (((M + 1) / 2 : ℕ) : ℝ) := by
    exact_mod_cast h2_nat
  have h3_real : (((M + 1) / 2 : ℕ) : ℝ) < (M : ℝ) := by
    exact_mod_cast h3_nat
  refine ⟨h1, ?_, h3_real⟩
  linarith

/-- Behrend's Cyclic Group Lower Bound: for every integer modulus `M ≥ 2`,
`((M : ℝ) / 2) * Real.exp (-4 * Real.sqrt (Real.log (M : ℝ))) ≤ (cyclicRothNumber M : ℝ)`. -/
theorem behrend_cyclic_lower_bound {M : ℕ} [NeZero M] (hM : 2 ≤ M) :
    ((M : ℝ) / 2) * Real.exp (-4 * Real.sqrt (Real.log (M : ℝ))) ≤
      (cyclicRothNumber M : ℝ) := by
  let N : ℕ := (M + 1) / 2
  obtain ⟨hN_one, hM_half, hNM_lt⟩ := half_succ_bounds_of_two_le hM
  have hN_pos : (0 : ℝ) < (N : ℝ) := by
    exact_mod_cast (Nat.succ_le_iff.mp hN_one)
  have hlog : Real.log (N : ℝ) ≤ Real.log (M : ℝ) :=
    Real.log_le_log hN_pos (le_of_lt hNM_lt)
  have hsqrt : Real.sqrt (Real.log (N : ℝ)) ≤ Real.sqrt (Real.log (M : ℝ)) :=
    Real.sqrt_le_sqrt hlog
  have hexp :
      Real.exp (-4 * Real.sqrt (Real.log (M : ℝ))) ≤
        Real.exp (-4 * Real.sqrt (Real.log (N : ℝ))) := by
    refine Real.exp_le_exp.mpr ?_
    linarith
  have hM_nonneg : (0 : ℝ) ≤ (M : ℝ) / 2 := by
    positivity
  have hexp_nonneg : (0 : ℝ) ≤ Real.exp (-4 * Real.sqrt (Real.log (M : ℝ))) :=
    le_of_lt (Real.exp_pos _)
  have hstep1 :
      ((M : ℝ) / 2) * Real.exp (-4 * Real.sqrt (Real.log (M : ℝ))) ≤
        (N : ℝ) * Real.exp (-4 * Real.sqrt (Real.log (N : ℝ))) :=
    mul_le_mul hM_half hexp hexp_nonneg (le_of_lt hN_pos)
  have hstep2 :
      (N : ℝ) * Real.exp (-4 * Real.sqrt (Real.log (N : ℝ))) ≤ (rothNumberNat N : ℝ) :=
    Behrend.roth_lower_bound
  have hstep3 : (rothNumberNat N : ℝ) ≤ (cyclicRothNumber M : ℝ) := by
    exact_mod_cast rothNumberNat_half_le_cyclicRothNumber M
  exact le_trans hstep1 (le_trans hstep2 hstep3)

/-- Specialization of Behrend's cyclic lower bound to prime-power or composite-power cyclic
groups `ZMod (m ^ n)` for `3 ≤ m` and `1 ≤ n`: `(m^n / 2) * exp (-4 * √(n * log m))` is at
most `cyclicRothNumber (m ^ n)`. -/
theorem behrend_cyclic_prime_power_lower_bound {m n : ℕ} [NeZero m] (hm : 3 ≤ m) (hn : 1 ≤ n) :
    ((m : ℝ) ^ n / 2) * Real.exp (-4 * Real.sqrt ((n : ℝ) * Real.log (m : ℝ))) ≤
      (cyclicRothNumber (m ^ n) : ℝ) := by
  have hm_pow : 2 ≤ m ^ n := by
    have h3 : 3 ≤ m ^ 1 := by
      simpa only [pow_one] using hm
    have hpow : m ^ 1 ≤ m ^ n := Nat.pow_le_pow_right (by omega) hn
    omega
  have hbase := behrend_cyclic_lower_bound (M := m ^ n) hm_pow
  have hcast : ((m ^ n : ℕ) : ℝ) = (m : ℝ) ^ n := Nat.cast_pow m n
  rw [hcast, Real.log_pow] at hbase
  exact hbase

/-- Quantitative square-root vs linear dominance lemma: for `0 ≤ L` and `0 < δ`, whenever
`64 * L / δ ^ 2 ≤ x`, one has `4 * Real.sqrt (x * L) ≤ x * δ / 2`. -/
private lemma four_mul_sqrt_le_half_mul {L δ x : ℝ} (hL : 0 ≤ L) (hδ : 0 < δ)
    (hx : 64 * L / δ ^ 2 ≤ x) :
    4 * Real.sqrt (x * L) ≤ x * δ / 2 := by
  have hx_nonneg : 0 ≤ x := le_trans (by positivity : 0 ≤ 64 * L / δ ^ 2) hx
  have hsqrt : Real.sqrt (x * L) ≤ x * δ / 8 := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    have hmul : 64 * L ≤ x * δ ^ 2 := (div_le_iff₀ (sq_pos_of_pos hδ)).mp hx
    have hmul_x : x * (64 * L) ≤ x * (x * δ ^ 2) :=
      mul_le_mul_of_nonneg_left hmul hx_nonneg
    nlinarith
  linarith

/-- Strict Asymptotic Dominance over Exponential Product Constructions: for every integer
base `m ≥ 3` and every real base `0 < c < m`, there exists `n₀ : ℕ` such that for all
`n ≥ n₀`, `c ^ n < (cyclicRothNumber (m ^ n) : ℝ)`. -/
theorem exists_pow_lt_cyclicRothNumber {m : ℕ} [NeZero m] (hm : 3 ≤ m)
    {c : ℝ} (hc_pos : 0 < c) (hcm : c < (m : ℝ)) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, c ^ n < (cyclicRothNumber (m ^ n) : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by
    exact_mod_cast (by omega : 0 < m)
  have hm_gt_one : (1 : ℝ) < (m : ℝ) := by
    exact_mod_cast (by omega : 1 < m)
  let L : ℝ := Real.log (m : ℝ)
  let δ : ℝ := Real.log (m : ℝ) - Real.log c
  have hL_pos : 0 < L := Real.log_pos hm_gt_one
  have hδ_pos : 0 < δ := sub_pos.mpr (Real.log_lt_log hc_pos hcm)
  let Bnd : ℝ := 64 * L / δ ^ 2 + 2 * Real.log 2 / δ
  refine ⟨Nat.ceil Bnd + 1, ?_⟩
  intro n hn
  have hn_one : 1 ≤ n := by
    omega
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hterm1_nonneg : 0 ≤ 64 * L / δ ^ 2 := by
    positivity
  have hterm2_pos : 0 < 2 * Real.log 2 / δ := by
    positivity
  have hn_gt_bnd : Bnd < (n : ℝ) := by
    have hceil : Bnd ≤ (Nat.ceil Bnd : ℝ) := Nat.le_ceil Bnd
    have hn_cast : (Nat.ceil Bnd : ℝ) + 1 ≤ (n : ℝ) := by
      exact_mod_cast hn
    linarith
  have hx1 : 64 * L / δ ^ 2 ≤ (n : ℝ) := by
    dsimp only [Bnd] at hn_gt_bnd
    linarith
  have hsqrt_part : 4 * Real.sqrt ((n : ℝ) * L) ≤ (n : ℝ) * δ / 2 :=
    four_mul_sqrt_le_half_mul (le_of_lt hL_pos) hδ_pos hx1
  have hlog2_part : Real.log 2 < (n : ℝ) * δ / 2 := by
    have hx2 : 2 * Real.log 2 / δ < (n : ℝ) := by
      dsimp only [Bnd] at hn_gt_bnd
      linarith
    have hmul : 2 * Real.log 2 < (n : ℝ) * δ := (div_lt_iff₀ hδ_pos).mp hx2
    linarith
  have hexp_ineq :
      (n : ℝ) * Real.log c <
        ((n : ℝ) * L - Real.log 2) + (-4 * Real.sqrt ((n : ℝ) * L)) := by
    dsimp only [δ] at hsqrt_part hlog2_part
    linarith
  have hc_pow_eq : c ^ n = Real.exp ((n : ℝ) * Real.log c) := by
    rw [← Real.exp_log (pow_pos hc_pos n), Real.log_pow]
  have hm_pow_half_eq :
      (m : ℝ) ^ n / 2 = Real.exp ((n : ℝ) * L - Real.log 2) := by
    have hmn_pos : 0 < (m : ℝ) ^ n := pow_pos hm_pos n
    rw [← Real.exp_log (by positivity : 0 < (m : ℝ) ^ n / 2),
      Real.log_div (ne_of_gt hmn_pos) two_ne_zero, Real.log_pow]
  have hlt_behrend :
      c ^ n < ((m : ℝ) ^ n / 2) * Real.exp (-4 * Real.sqrt ((n : ℝ) * L)) := by
    rw [hc_pow_eq, hm_pow_half_eq, ← Real.exp_add]
    exact Real.exp_lt_exp.mpr hexp_ineq
  exact lt_of_lt_of_le hlt_behrend (behrend_cyclic_prime_power_lower_bound hm hn_one)

/-- Absorbing arbitrary positive constant prefactors `C > 0`: for every `m ≥ 3`, `C > 0`, and
`0 < c < m`, there exists `n₀ : ℕ` such that for all `n ≥ n₀`,
`C * c ^ n < (cyclicRothNumber (m ^ n) : ℝ)`. -/
theorem exists_const_mul_pow_lt_cyclicRothNumber {m : ℕ} [NeZero m] (hm : 3 ≤ m)
    {C c : ℝ} (hC : 0 < C) (hc_pos : 0 < c) (hcm : c < (m : ℝ)) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, C * c ^ n < (cyclicRothNumber (m ^ n) : ℝ) := by
  let c' : ℝ := (c + (m : ℝ)) / 2
  have hc'_pos : 0 < c' := by
    dsimp only [c']
    linarith
  have hc'_lt_m : c' < (m : ℝ) := by
    dsimp only [c']
    linarith
  have hc_lt_c' : c < c' := by
    dsimp only [c']
    linarith
  obtain ⟨n₁, hn₁⟩ := exists_pow_lt_cyclicRothNumber hm hc'_pos hc'_lt_m
  let ratio : ℝ := c' / c
  have hratio_gt_one : 1 < ratio := (one_lt_div hc_pos).mpr hc_lt_c'
  have hlog_ratio : 0 < Real.log ratio := Real.log_pos hratio_gt_one
  let n₂ : ℕ := Nat.ceil (max 0 (Real.log C) / Real.log ratio) + 1
  refine ⟨max n₁ n₂, ?_⟩
  intro n hn
  have hn_ge_n1 : n₁ ≤ n := le_trans (le_max_left n₁ n₂) hn
  have hn_ge_n2 : n₂ ≤ n := le_trans (le_max_right n₁ n₂) hn
  have hC_le_ratio : C ≤ ratio ^ n := by
    have hn_gt : max 0 (Real.log C) / Real.log ratio < (n : ℝ) := by
      have hceil := Nat.le_ceil (max 0 (Real.log C) / Real.log ratio)
      have hcast :
          (Nat.ceil (max 0 (Real.log C) / Real.log ratio) : ℝ) + 1 ≤ (n : ℝ) := by
        exact_mod_cast hn_ge_n2
      linarith
    have hlogC : Real.log C < (n : ℝ) * Real.log ratio :=
      lt_of_le_of_lt (le_max_right 0 (Real.log C)) ((div_lt_iff₀ hlog_ratio).mp hn_gt)
    have hratio_pow_pos : 0 < ratio ^ n := pow_pos (lt_trans zero_lt_one hratio_gt_one) n
    rw [← Real.log_le_log_iff hC hratio_pow_pos, Real.log_pow]
    exact le_of_lt hlogC
  have hC_mul_le : C * c ^ n ≤ c' ^ n := by
    have hmul := mul_le_mul_of_nonneg_right hC_le_ratio (pow_nonneg (le_of_lt hc_pos) n)
    have hratio_mul : ratio ^ n * c ^ n = c' ^ n := by
      rw [← mul_pow]
      dsimp only [ratio]
      rw [div_mul_cancel₀ c' (ne_of_gt hc_pos)]
    rwa [hratio_mul] at hmul
  exact lt_of_le_of_lt hC_mul_le (hn₁ n hn_ge_n1)

/-- The no-carry binary product cap `{0, 1}^n` inside the product group `Fin n → ZMod m`. -/
def binaryCubeProduct (m n : ℕ) : Finset (Fin n → ZMod m) :=
  Fintype.piFinset (fun _ : Fin n ↦ ({0, 1} : Finset (ZMod m)))

/-- Membership in `binaryCubeProduct m n` means every coordinate lies in `{0, 1}`. -/
@[scoped simp]
theorem mem_binaryCubeProduct {m n : ℕ} {x : Fin n → ZMod m} :
    x ∈ binaryCubeProduct m n ↔ ∀ i : Fin n, x i = 0 ∨ x i = 1 := by
  simp only [binaryCubeProduct, Fintype.mem_piFinset, Finset.mem_insert, Finset.mem_singleton]

/-- The zero vector belongs to `binaryCubeProduct m n` for all `m` and `n`. -/
theorem zero_mem_binaryCubeProduct (m n : ℕ) :
    (0 : Fin n → ZMod m) ∈ binaryCubeProduct m n := by
  rw [mem_binaryCubeProduct]
  intro _
  exact Or.inl rfl

/-- When `2 ≤ m`, `0 ≠ 1` in `ZMod m`, so `binaryCubeProduct m n` has exact cardinality `2 ^ n`. -/
theorem card_binaryCubeProduct {m : ℕ} (hm : 2 ≤ m) (n : ℕ) :
    (binaryCubeProduct m n).card = 2 ^ n := by
  have h01 : (0 : ZMod m) ≠ (1 : ZMod m) := by
    intro hEq
    have hval : ZMod.val (0 : ZMod m) = ZMod.val (1 : ZMod m) := congrArg ZMod.val hEq
    rw [ZMod.val_zero, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega : 1 < m)] at hval
    omega
  simp only [binaryCubeProduct, Fintype.card_piFinset, Finset.prod_const, Finset.card_fin]
  rw [Finset.card_pair h01]

/-- Concrete ternary specialization: `binaryCubeProduct 3 n` has cardinality `2 ^ n`. -/
theorem card_binaryCubeProduct_three (n : ℕ) :
    (binaryCubeProduct 3 n).card = 2 ^ n :=
  card_binaryCubeProduct (by decide) n

/-- For `3 ≤ m`, `{0, 1} ⊆ ZMod m` is `ThreeAPFree`, so its `n`-fold product
`binaryCubeProduct m n` is `ThreeAPFree` in `Fin n → ZMod m`. -/
theorem threeAPFree_binaryCubeProduct {m : ℕ} (hm : 3 ≤ m) (n : ℕ) :
    ThreeAPFree (binaryCubeProduct m n : Set (Fin n → ZMod m)) := by
  have hpair_eq :
      (({0, 1} : Finset ℕ).image (Nat.cast : ℕ → ZMod m)) = ({0, 1} : Finset (ZMod m)) := by
    ext z
    simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨a, rfl | rfl, rfl⟩
      · exact Or.inl Nat.cast_zero
      · exact Or.inr Nat.cast_one
    · rintro (rfl | rfl)
      · exact ⟨0, Or.inl rfl, Nat.cast_zero⟩
      · exact ⟨1, Or.inr rfl, Nat.cast_one⟩
  have hnat_free : ThreeAPFree (({0, 1} : Finset ℕ) : Set ℕ) := by
    intro a ha b hb c hc habc
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at ha hb hc
    omega
  have hpair_free : ThreeAPFree (({0, 1} : Finset (ZMod m)) : Set (ZMod m)) := by
    rw [← hpair_eq]
    refine threeAPFree_image_natCast_zmod (N := 2) (M := m) ?_ ?_ hnat_free
    · omega
    · intro a ha
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rw [Finset.mem_range]
      omega
  intro x hx y hy z hz hxyz
  rw [Finset.mem_coe, mem_binaryCubeProduct] at hx hy hz
  funext i
  have hxi : x i ∈ (({0, 1} : Finset (ZMod m)) : Set (ZMod m)) := by
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
    exact hx i
  have hyi : y i ∈ (({0, 1} : Finset (ZMod m)) : Set (ZMod m)) := by
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
    exact hy i
  have hzi : z i ∈ (({0, 1} : Finset (ZMod m)) : Set (ZMod m)) := by
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
    exact hz i
  exact hpair_free hxi hyi hzi (congr_fun hxyz i)

/-- Unconditional ternary producer: `binaryCubeProduct 3 n` is `ThreeAPFree` in `Fin n → ZMod 3`. -/
theorem threeAPFree_binaryCubeProduct_three (n : ℕ) :
    ThreeAPFree (binaryCubeProduct 3 n : Set (Fin n → ZMod 3)) :=
  threeAPFree_binaryCubeProduct (by decide) n

/-- For `3 ≤ m`, the matched-order cyclic group `ZMod (m ^ n)` strictly beats the `2 ^ n`
binary cube construction for all sufficiently large `n`. -/
theorem exists_two_pow_lt_cyclicRothNumber {m : ℕ} [NeZero m] (hm : 3 ≤ m) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, 2 ^ n < cyclicRothNumber (m ^ n) := by
  have h2m : (2 : ℝ) < (m : ℝ) := by
    exact_mod_cast (by omega : 2 < m)
  obtain ⟨n₀, hn₀⟩ := exists_pow_lt_cyclicRothNumber hm zero_lt_two h2m
  refine ⟨n₀, ?_⟩
  intro n hn
  have hreal : ((2 ^ n : ℕ) : ℝ) < (cyclicRothNumber (m ^ n) : ℝ) := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using hn₀ n hn
  exact_mod_cast hreal

/-!
### Section 5: Concrete Shell Evaluations, Small Cyclic Roth Numbers, and Wrap-Around Sharpness
-/

private lemma sq_eq_self_of_lt_two {t : ℕ} (ht : t < 2) : t ^ 2 = t := by
  rcases (by omega : t = 0 ∨ t = 1) with rfl | rfl
  · norm_num
  · norm_num

private lemma fin2_ext {x y : Fin 2 → ℕ} (h0 : x 0 = y 0) (h1 : x 1 = y 1) : x = y := by
  funext i
  fin_cases i
  · exact h0
  · exact h1

private lemma fin3_ext {x y : Fin 3 → ℕ} (h0 : x 0 = y 0) (h1 : x 1 = y 1) (h2 : x 2 = y 2) :
    x = y := by
  funext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

/-- Explicit planar shell evaluation at `k = 2, d = 2, r = 1`:
`sphereBox 2 2 1 = {![0, 1], ![1, 0]}`. -/
theorem sphereBox_two_two_one :
    sphereBox 2 2 1 = {![0, 1], ![1, 0]} := by
  ext x
  rw [mem_sphereBox, Fin.sum_univ_two, Finset.mem_insert, Finset.mem_singleton, Fin.forall_fin_two]
  constructor
  · rintro ⟨⟨hx0, hx1⟩, hsum⟩
    rw [sq_eq_self_of_lt_two hx0, sq_eq_self_of_lt_two hx1] at hsum
    rcases (by omega : (x 0 = 0 ∧ x 1 = 1) ∨ (x 0 = 1 ∧ x 1 = 0)) with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · exact Or.inl (fin2_ext h0 h1)
    · exact Or.inr (fin2_ext h0 h1)
  · rintro (rfl | rfl)
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      omega
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      omega

/-- The planar unit shell `sphereBox 2 2 1` has cardinality `2`. -/
theorem card_sphereBox_two_two_one :
    (sphereBox 2 2 1).card = 2 := by
  rw [sphereBox_two_two_one, Finset.card_pair]
  intro hEq
  have h0 : (![0, 1] : Fin 2 → ℕ) 0 = (![1, 0] : Fin 2 → ℕ) 0 := congr_fun hEq 0
  simp only [Matrix.cons_val_zero] at h0
  omega

private lemma lt_three_sq_sum_eq_five {a b : ℕ} (ha : a < 3) (hb : b < 3)
    (hsum : a ^ 2 + b ^ 2 = 5) :
    (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) := by
  rcases (by omega : a = 0 ∨ a = 1 ∨ a = 2) with rfl | rfl | rfl
  · rcases (by omega : b = 0 ∨ b = 1 ∨ b = 2) with rfl | rfl | rfl
    · omega
    · omega
    · omega
  · rcases (by omega : b = 0 ∨ b = 1 ∨ b = 2) with rfl | rfl | rfl
    · omega
    · omega
    · exact Or.inl ⟨rfl, rfl⟩
  · rcases (by omega : b = 0 ∨ b = 1 ∨ b = 2) with rfl | rfl | rfl
    · omega
    · exact Or.inr ⟨rfl, rfl⟩
    · omega

/-- Explicit planar shell evaluation at `k = 2, d = 3, r = 5`:
`sphereBox 2 3 5 = {![1, 2], ![2, 1]}`. -/
theorem sphereBox_two_three_five :
    sphereBox 2 3 5 = {![1, 2], ![2, 1]} := by
  ext x
  rw [mem_sphereBox, Fin.sum_univ_two, Finset.mem_insert, Finset.mem_singleton, Fin.forall_fin_two]
  constructor
  · rintro ⟨⟨hx0, hx1⟩, hsum⟩
    rcases lt_three_sq_sum_eq_five hx0 hx1 hsum with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · exact Or.inl (fin2_ext h0 h1)
    · exact Or.inr (fin2_ext h0 h1)
  · rintro (rfl | rfl)
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      omega
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      omega

/-- The planar radius-`√5` shell `sphereBox 2 3 5` has cardinality `2`. -/
theorem card_sphereBox_two_three_five :
    (sphereBox 2 3 5).card = 2 := by
  rw [sphereBox_two_three_five, Finset.card_pair]
  intro hEq
  have h0 : (![1, 2] : Fin 2 → ℕ) 0 = (![2, 1] : Fin 2 → ℕ) 0 := congr_fun hEq 0
  simp only [Matrix.cons_val_zero] at h0
  omega

private lemma unit_vec3_mem_sphereBox :
    (![1, 0, 0] : Fin 3 → ℕ) ∈ sphereBox 3 2 1 ∧
      (![0, 1, 0] : Fin 3 → ℕ) ∈ sphereBox 3 2 1 ∧
      (![0, 0, 1] : Fin 3 → ℕ) ∈ sphereBox 3 2 1 := by
  simp only [mem_sphereBox, Fin.sum_univ_three]
  refine ⟨⟨fun i ↦ ?_, by decide⟩, ⟨fun i ↦ ?_, by decide⟩, ⟨fun i ↦ ?_, by decide⟩⟩
  · fin_cases i
    · decide
    · decide
    · decide
  · fin_cases i
    · decide
    · decide
    · decide
  · fin_cases i
    · decide
    · decide
    · decide

/-- Spatial unit shell evaluation at `k = 3, d = 2, r = 1`:
`sphereBox 3 2 1 = {![1, 0, 0], ![0, 1, 0], ![0, 0, 1]}`. -/
theorem sphereBox_three_two_one :
    sphereBox 3 2 1 = {![1, 0, 0], ![0, 1, 0], ![0, 0, 1]} := by
  ext x
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hx_mem
    rw [mem_sphereBox, Fin.sum_univ_three] at hx_mem
    rcases hx_mem with ⟨hx, hsum⟩
    rw [sq_eq_self_of_lt_two (hx 0), sq_eq_self_of_lt_two (hx 1),
      sq_eq_self_of_lt_two (hx 2)] at hsum
    rcases (by omega :
        (x 0 = 1 ∧ x 1 = 0 ∧ x 2 = 0) ∨
        (x 0 = 0 ∧ x 1 = 1 ∧ x 2 = 0) ∨
        (x 0 = 0 ∧ x 1 = 0 ∧ x 2 = 1)) with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
    · exact Or.inl (fin3_ext h0 h1 h2)
    · exact Or.inr (Or.inl (fin3_ext h0 h1 h2))
    · exact Or.inr (Or.inr (fin3_ext h0 h1 h2))
  · rintro (rfl | rfl | rfl)
    · exact unit_vec3_mem_sphereBox.1
    · exact unit_vec3_mem_sphereBox.2.1
    · exact unit_vec3_mem_sphereBox.2.2

/-- The spatial unit shell `sphereBox 3 2 1` has cardinality `3`. -/
theorem card_sphereBox_three_two_one :
    (sphereBox 3 2 1).card = 3 := by
  rw [sphereBox_three_two_one, Finset.card_insert_of_notMem, Finset.card_pair]
  · intro hEq
    exact absurd (congr_fun hEq 1) (by decide)
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun hEq ↦ absurd (congr_fun hEq 0) (by decide),
      fun hEq ↦ absurd (congr_fun hEq 0) (by decide)⟩

/-- Concrete base-`3` evaluations on `sphereBox 2 2 1`: `![1, 0]` encodes to `1` and `![0, 1]`
encodes to `3`. -/
theorem baseEncode_three_planar_witnesses :
    baseEncode 3 (![1, 0] : Fin 2 → ℕ) = 1 ∧
      baseEncode 3 (![0, 1] : Fin 2 → ℕ) = 3 := by
  simp only [baseEncode, Fin.sum_univ_two, Fin.val_zero, pow_zero, Fin.val_one, pow_one,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  omega

/-- Concrete base-`5` evaluations on `sphereBox 2 3 5`: `![2, 1]` encodes to `7` and `![1, 2]`
encodes to `11`. -/
theorem baseEncode_five_planar_witnesses :
    baseEncode 5 (![2, 1] : Fin 2 → ℕ) = 7 ∧
      baseEncode 5 (![1, 2] : Fin 2 → ℕ) = 11 := by
  simp only [baseEncode, Fin.sum_univ_two, Fin.val_zero, pow_zero, Fin.val_one, pow_one,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  omega

/-- Exact evaluation `cyclicRothNumber 1 = 1` on the trivial group `ZMod 1`. -/
@[scoped simp]
theorem cyclicRothNumber_one :
    cyclicRothNumber 1 = 1 :=
  le_antisymm (cyclicRothNumber_le 1) (one_le_cyclicRothNumber 1)

/-- Exact evaluation `cyclicRothNumber 2 = 1`: in `ZMod 2`, `0 + 0 = 1 + 1` prevents `{0, 1}`
from being `ThreeAPFree`, illustrating strict inequality `cyclicRothNumber 2 < rothNumberNat 2`. -/
@[scoped simp]
theorem cyclicRothNumber_two :
    cyclicRothNumber 2 = 1 := by
  refine le_antisymm ?_ (one_le_cyclicRothNumber 2)
  refine Nat.le_of_lt_succ ?_
  refine addRothNumber_lt_of_forall_not_threeAPFree ?_
  decide

/-- Exact evaluation `rothNumberNat 2 = 2`: `{0, 1} ⊆ Finset.range 2` is `ThreeAPFree` in `ℕ`. -/
theorem rothNumberNat_two :
    rothNumberNat 2 = 2 := by
  refine le_antisymm (rothNumberNat_le 2) ?_
  have hfree : ThreeAPFree ((Finset.range 2 : Finset ℕ) : Set ℕ) := by
    intro a ha b hb c hc habc
    simp only [Finset.mem_coe, Finset.mem_range] at ha hb hc
    omega
  exact ThreeAPFree.le_rothNumberNat (Finset.range 2) hfree (fun _ hx ↦ Finset.mem_range.mp hx)
    (Finset.card_range 2)

/-- Exact evaluation `cyclicRothNumber 3 = 2` on `ZMod 3`. -/
@[scoped simp]
theorem cyclicRothNumber_three :
    cyclicRothNumber 3 = 2 := by
  have hlo : 2 ≤ cyclicRothNumber 3 := by
    have h := rothNumberNat_half_le_cyclicRothNumber 3
    simpa only [Nat.reduceAdd, Nat.reduceDiv, rothNumberNat_two] using h
  refine le_antisymm ?_ hlo
  refine Nat.le_of_lt_succ ?_
  refine addRothNumber_lt_of_forall_not_threeAPFree ?_
  decide

/-- Exact evaluation `cyclicRothNumber 4 = 2` on `ZMod 4`. -/
@[scoped simp]
theorem cyclicRothNumber_four :
    cyclicRothNumber 4 = 2 := by
  have hlo : 2 ≤ cyclicRothNumber 4 := by
    have h := rothNumberNat_half_le_cyclicRothNumber 4
    simpa only [Nat.reduceAdd, Nat.reduceDiv, rothNumberNat_two] using h
  refine le_antisymm ?_ hlo
  refine Nat.le_of_lt_succ ?_
  refine addRothNumber_lt_of_forall_not_threeAPFree ?_
  decide

/-- Exact evaluation `cyclicRothNumber 5 = 2` on `ZMod 5`: every 3-element subset of `ZMod 5`
contains a nontrivial three-term progression. -/
@[scoped simp]
theorem cyclicRothNumber_five :
    cyclicRothNumber 5 = 2 := by
  have hlo : 2 ≤ cyclicRothNumber 5 := by
    have hmono : rothNumberNat 2 ≤ rothNumberNat ((5 + 1) / 2) :=
      rothNumberNat.mono (by decide)
    rw [rothNumberNat_two] at hmono
    exact le_trans hmono (rothNumberNat_half_le_cyclicRothNumber 5)
  refine le_antisymm ?_ hlo
  refine Nat.le_of_lt_succ ?_
  refine addRothNumber_lt_of_forall_not_threeAPFree ?_
  decide

/-- The progression-free integer witness `{0, 1, 3} ⊆ Finset.range 4` demonstrating sharpness
of the `2 * N ≤ M + 1` no-carry cyclic threshold. -/
def wrapAroundSet : Finset ℕ :=
  {0, 1, 3}

/-- `wrapAroundSet` is contained in `Finset.range 4`. -/
theorem wrapAroundSet_subset_range_four :
    wrapAroundSet ⊆ Finset.range 4 := by
  intro x hx
  simp only [wrapAroundSet, Finset.mem_insert, Finset.mem_singleton] at hx
  rw [Finset.mem_range]
  omega

/-- `wrapAroundSet` has cardinality `3`. -/
@[scoped simp]
theorem card_wrapAroundSet :
    wrapAroundSet.card = 3 := by
  decide

/-- `wrapAroundSet = {0, 1, 3}` is `ThreeAPFree` in `ℕ`: its pairwise sums lie in
`{0, 1, 2, 3, 4, 6}` while its doubles `b + b` lie in `{0, 2, 6}`, intersecting only when
`a = b = c`. -/
theorem threeAPFree_wrapAroundSet :
    ThreeAPFree (wrapAroundSet : Set ℕ) := by
  intro a ha b hb c hc habc
  simp only [wrapAroundSet, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at ha hb hc
  omega

/-- Exact evaluation `rothNumberNat 4 = 3`, attained by `wrapAroundSet = {0, 1, 3}` while
`{0, 1, 2, 3}` contains `0 + 2 = 1 + 1`. -/
theorem rothNumberNat_four :
    rothNumberNat 4 = 3 := by
  have hlo : 3 ≤ rothNumberNat 4 :=
    ThreeAPFree.le_rothNumberNat wrapAroundSet threeAPFree_wrapAroundSet
      (fun x hx ↦ Finset.mem_range.mp (wrapAroundSet_subset_range_four hx)) card_wrapAroundSet
  refine le_antisymm ?_ hlo
  have hnot_full : ¬ ThreeAPFree ((Finset.range 4 : Finset ℕ) : Set ℕ) := by
    intro hfree
    have h01 : (0 : ℕ) = 1 :=
      hfree (by decide) (by decide) (by decide : 2 ∈ (Finset.range 4 : Set ℕ)) (by omega)
    omega
  obtain ⟨S, hS, hcard, hfree⟩ := rothNumberNat_spec 4
  by_contra hgt
  have hS_eq : S = Finset.range 4 := by
    refine Finset.eq_of_subset_of_card_le hS ?_
    rw [Finset.card_range]
    omega
  rw [hS_eq] at hfree
  exact hnot_full hfree

/-- Even at `N = 4, M = 5` (where `N ≤ M` holds so `Nat.cast` is injective on `wrapAroundSet`),
the image of `wrapAroundSet = {0, 1, 3}` in `ZMod 5` has cardinality `3`. -/
theorem card_image_wrapAroundSet_zmod_five :
    (wrapAroundSet.image (Nat.cast : ℕ → ZMod 5)).card = 3 := by
  rw [Finset.card_image_of_injOn
    (natCast_injOn_of_subset_range (by decide : 4 ≤ 5) wrapAroundSet_subset_range_four)]
  exact card_wrapAroundSet

/-- Wrap-around counterexample at `N = 4, M = 5 < 2 * 4 - 1 = 7`: although
`wrapAroundSet = {0, 1, 3} ⊆ Finset.range 4` is `ThreeAPFree` in `ℕ` and injects into `ZMod 5`,
its image `{0, 1, 3}` in `ZMod 5` fails `ThreeAPFree` because `1 + 0 ≡ 3 + 3 = 6 ≡ 1 (mod 5)`. -/
theorem not_threeAPFree_image_wrapAroundSet_zmod_five :
    ¬ ThreeAPFree
      ((wrapAroundSet.image (Nat.cast : ℕ → ZMod 5) : Finset (ZMod 5)) : Set (ZMod 5)) := by
  intro hfree
  have h1 : (1 : ZMod 5) ∈ (wrapAroundSet.image (Nat.cast : ℕ → ZMod 5) : Set (ZMod 5)) :=
    Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨1, by decide, Nat.cast_one⟩)
  have h3 : (3 : ZMod 5) ∈ (wrapAroundSet.image (Nat.cast : ℕ → ZMod 5) : Set (ZMod 5)) :=
    Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨3, by decide, rfl⟩)
  have h0 : (0 : ZMod 5) ∈ (wrapAroundSet.image (Nat.cast : ℕ → ZMod 5) : Set (ZMod 5)) :=
    Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨0, by decide, Nat.cast_zero⟩)
  exact absurd (hfree h1 h3 h0 (by decide)) (by decide)

/-- Exact boundary failure at `N = 4, M = 6 = 2 * 4 - 2`: even one modulus below the sharp
threshold `2 * N - 1 = 7`, the image of `wrapAroundSet = {0, 1, 3}` in `ZMod 6` fails
`ThreeAPFree` via `0 + 0 ≡ 3 + 3 = 6 ≡ 0 (mod 6)`. -/
theorem not_threeAPFree_image_wrapAroundSet_zmod_six :
    ¬ ThreeAPFree
      ((wrapAroundSet.image (Nat.cast : ℕ → ZMod 6) : Finset (ZMod 6)) : Set (ZMod 6)) := by
  intro hfree
  have h0 : (0 : ZMod 6) ∈ (wrapAroundSet.image (Nat.cast : ℕ → ZMod 6) : Set (ZMod 6)) :=
    Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨0, by decide, Nat.cast_zero⟩)
  have h3 : (3 : ZMod 6) ∈ (wrapAroundSet.image (Nat.cast : ℕ → ZMod 6) : Set (ZMod 6)) :=
    Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨3, by decide, rfl⟩)
  exact absurd (hfree h0 h3 h0 (by decide)) (by decide)

/-- Right at the sharp no-carry threshold `M = 2 * 4 - 1 = 7`, `wrapAroundSet = {0, 1, 3}`
transfers cleanly to a `ThreeAPFree` subset of `ZMod 7` of cardinality `3`, giving
`3 ≤ cyclicRothNumber 7`. -/
theorem threeAPFree_image_wrapAroundSet_zmod_seven :
    ThreeAPFree ((wrapAroundSet.image (Nat.cast : ℕ → ZMod 7) : Finset (ZMod 7)) : Set (ZMod 7)) ∧
      3 ≤ cyclicRothNumber 7 := by
  have hfree := threeAPFree_image_natCast_zmod (N := 4) (M := 7) (by decide)
    wrapAroundSet_subset_range_four threeAPFree_wrapAroundSet
  have hcard := card_image_natCast_zmod (N := 4) (M := 7) (by decide)
    wrapAroundSet_subset_range_four
  rw [card_wrapAroundSet] at hcard
  refine ⟨hfree, ?_⟩
  rw [← hcard]
  exact card_le_cyclicRothNumber hfree

/-- Comprehensive sharpness package for the `N = 4, M = 5` wrap-around phenomenon and the
sharp transition at `M = 2 * N - 1 = 7`. -/
theorem no_carry_threshold_sharp_four_five :
    wrapAroundSet ⊆ Finset.range 4 ∧
      wrapAroundSet.card = 3 ∧
      ThreeAPFree (wrapAroundSet : Set ℕ) ∧
      (wrapAroundSet.image (Nat.cast : ℕ → ZMod 5)).card = 3 ∧
      ¬ ThreeAPFree
        ((wrapAroundSet.image (Nat.cast : ℕ → ZMod 5) : Finset (ZMod 5)) : Set (ZMod 5)) ∧
      cyclicRothNumber 5 < rothNumberNat 4 := by
  refine ⟨wrapAroundSet_subset_range_four, card_wrapAroundSet, threeAPFree_wrapAroundSet,
    card_image_wrapAroundSet_zmod_five, not_threeAPFree_image_wrapAroundSet_zmod_five, ?_⟩
  rw [cyclicRothNumber_five, rothNumberNat_four]
  decide

end MeshulamCapSet.BehrendCyclicShell
