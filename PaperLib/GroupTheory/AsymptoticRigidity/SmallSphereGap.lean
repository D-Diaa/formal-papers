module

public import PaperLib.GroupTheory.AsymptoticRigidity.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Nilpotent

import PaperLib.GroupTheory.AsymptoticRigidity.BassGuivarch.Degree
import PaperLib.GroupTheory.AsymptoticRigidity.BassGuivarch.Theorem
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Order.ConditionallyCompleteLattice.Finset

/-!
# Cayley Spheres, the Small Sphere Property, and the Small Gap Property

Under standard Lean axioms, general word-metric sphere and ball-gap geometry for finitely
generated groups equipped with finite unital symmetric generating sets (`Group.IsFiniteSymmGenSet`),
including translated Cayley balls (`Group.cayleyBallAt`), Cayley spheres (`Group.cayleySphere`),
discrete geodesic interpolation (`Group.exists_mem_cayleySphere_between`), infinite-group sphere
nonemptiness (`Group.cayleySphere_nonempty_of_infinite`), the small sphere property
(`Group.HasSmallSphereProperty`), ball-gap and ball-overlap volume ratios
(`Group.cayleyBallGapRatio`, `Group.cayleyBallOverlapRatio`, `Group.smallGapEta`), the small gap
property (`Group.HasSmallGapProperty`), exact verifications on `Multiplicative ℤ` and sharpness
counterexamples, and the canonical open conjecture (`Group.SmallGapConjecture`).

## Main declarations

* `Group.cayleyBallAt`, `Group.cayleySphere`, `Group.exists_mem_cayleySphere_between`,
  `Group.cayleySphere_nonempty_of_infinite`, `Group.radius_le_two_mul_of_cayleyBallAt_subset`.
* `Group.HasSmallSphereProperty`, `Group.hasSmallSphereProperty_iff_cayleySphere_one`,
  `Group.hasSmallSphereProperty_iff_natPow_of_one_le_floor`,
  `Group.hasSmallSphereProperty_iff_natPow_of_infinite`,
  `Group.HasSmallSphereProperty.hasPolynomialGrowthSet`,
  `Group.hasSmallSphereProperty_of_finite`, `Group.hasSmallSphereProperty_intSymmGenSet`,
  `Group.not_hasSmallSphereProperty_freeGroupFin2SymmGenSet`.
* `Group.cayleyBallGapRatio`, `Group.isGreatest_cayleyBallGapRatio`,
  `Group.cayleyBallOverlapRatio`, `Group.isGreatest_cayleyBallOverlapRatio`,
  `Group.smallGapEta`, `Group.monotone_smallGapEta`, `Group.tendsto_smallGapEta_atTop`,
  `Group.smallGapEta_eq_sInf_of_infinite`, `Group.smallGapEta_eq_zero_of_one_lt`.
* `Group.HasSmallGapProperty`, `Group.hasSmallGapProperty_iff_exists_nat`,
  `Group.hasSmallGapProperty_intSymmGenSet`,
  `Group.not_hasSmallGapProperty_prod_intSymmGenSet_one`.
* `Group.SmallGapConjecture`, `Group.SmallGapConjecture.hasSmallGapProperty`,
  `Group.SmallGapConjecture.exists_nat_smallGapEta`,
  `Group.smallGapConjecture_verified_intSymmGenSet`.
-/

public section

open Filter Set
open scoped ENNReal NNReal Pointwise Topology

namespace Group

/-! ### Translated Cayley Balls, Cayley Spheres, and Infinite-Group Sphere Nonemptiness -/

section CayleyBallsAndSpheres

variable {G : Type*} [Group G]

/-- Closed Cayley ball $B_S(g, n) = \{h \in G \mid d_S(g, h) \le n\}$ centered at $g \in G$ of
word-metric radius $n \in \mathbb{N}$. -/
def cayleyBallAt (S : Set G) (g : G) (n : ℕ) : Set G :=
  {h : G | cayleyWordDist S g h ≤ n}

/-- Unfolding identity for `Group.cayleyBallAt`. -/
theorem cayleyBallAt_def (S : Set G) (g : G) (n : ℕ) :
    cayleyBallAt S g n = {h : G | cayleyWordDist S g h ≤ n} := by rfl

/-- Membership characterization for `Group.cayleyBallAt`. -/
@[simp, grind =]
theorem mem_cayleyBallAt_iff {S : Set G} {g h : G} {n : ℕ} :
    h ∈ cayleyBallAt S g n ↔ cayleyWordDist S g h ≤ n := by rfl

/-- Every center $g \in G$ belongs to its own Cayley ball `cayleyBallAt S g n`. -/
theorem self_mem_cayleyBallAt (S : Set G) (g : G) (n : ℕ) : g ∈ cayleyBallAt S g n := by
  simp

/-- Monotonicity of `Group.cayleyBallAt` in the radius. -/
theorem cayleyBallAt_mono {S : Set G} {g : G} {m n : ℕ} (hmn : m ≤ n) :
    cayleyBallAt S g m ⊆ cayleyBallAt S g n :=
  fun _ hh ↦ le_trans hh hmn

/-- For a finite unital symmetric generating set $S$, the Cayley ball centered at $1$ agrees with
`Group.cayleyBall S n`. -/
theorem cayleyBallAt_one {S : Set G} (hS : IsFiniteSymmGenSet S) (n : ℕ) :
    cayleyBallAt S 1 n = cayleyBall S n := by
  ext h
  rw [mem_cayleyBallAt_iff, cayleyWordDist_one_left, hS.cayleyWordLength_le_iff]

/-- For a finite unital symmetric generating set $S$, the radius-$0$ Cayley ball centered at $g$ is
the singleton `{g}`. -/
theorem cayleyBallAt_zero {S : Set G} (hS : IsFiniteSymmGenSet S) (g : G) :
    cayleyBallAt S g 0 = {g} := by
  ext h
  rw [mem_cayleyBallAt_iff, Nat.le_zero, hS.cayleyWordDist_eq_zero_iff, Set.mem_singleton_iff,
    eq_comm]

/-- Left-translation covariance $B_S(a g, n) = a \cdot B_S(g, n)$ of `Group.cayleyBallAt`. -/
theorem cayleyBallAt_mul_left (S : Set G) (a g : G) (n : ℕ) :
    cayleyBallAt S (a * g) n = (a * ·) '' cayleyBallAt S g n := by
  ext x
  constructor
  · intro hx
    refine ⟨a⁻¹ * x, ?_, mul_inv_cancel_left a x⟩
    rw [mem_cayleyBallAt_iff, ← cayleyWordDist_mul_left S a g (a⁻¹ * x), mul_inv_cancel_left]
    exact hx
  · rintro ⟨y, hy, rfl⟩
    rw [mem_cayleyBallAt_iff, cayleyWordDist_mul_left]
    exact hy

/-- For a finite unital symmetric generating set $S$, $B_S(g, n) = g \cdot B_S(n)$. -/
theorem cayleyBallAt_eq_image_cayleyBall {S : Set G} (hS : IsFiniteSymmGenSet S) (g : G) (n : ℕ) :
    cayleyBallAt S g n = (g * ·) '' cayleyBall S n := by
  simpa only [mul_one, cayleyBallAt_one hS] using cayleyBallAt_mul_left S g 1 n

/-- Every translated Cayley ball over a finite unital symmetric generating set is finite. -/
theorem finite_cayleyBallAt {S : Set G} (hS : IsFiniteSymmGenSet S) (g : G) (n : ℕ) :
    (cayleyBallAt S g n).Finite := by
  rw [cayleyBallAt_eq_image_cayleyBall hS]
  exact (finite_cayleyBall hS.finite n).image _

/-- Every translated Cayley ball $B_S(g, n)$ over `IsFiniteSymmGenSet S` has cardinality
`cayleyGrowth S n`. -/
theorem ncard_cayleyBallAt_eq_cayleyGrowth {S : Set G} (hS : IsFiniteSymmGenSet S) (g : G)
    (n : ℕ) : (cayleyBallAt S g n).ncard = cayleyGrowth S n := by
  rw [cayleyBallAt_eq_image_cayleyBall hS, Set.ncard_image_of_injective _ (mul_right_injective g),
    cayleyBall_def, ← cayleyGrowth_def]

/-- Cayley sphere $\partial B_S(g, n) = \{h \in G \mid d_S(g, h) = n\}$ centered at $g \in G$ of
radius $n \in \mathbb{N}$. -/
def cayleySphere (S : Set G) (g : G) (n : ℕ) : Set G :=
  {h : G | cayleyWordDist S g h = n}

/-- Unfolding identity for `Group.cayleySphere`. -/
theorem cayleySphere_def (S : Set G) (g : G) (n : ℕ) :
    cayleySphere S g n = {h : G | cayleyWordDist S g h = n} := by rfl

/-- Membership characterization for `Group.cayleySphere`. -/
@[simp, grind =]
theorem mem_cayleySphere_iff {S : Set G} {g h : G} {n : ℕ} :
    h ∈ cayleySphere S g n ↔ cayleyWordDist S g h = n := by rfl

/-- Every Cayley sphere of radius $n$ is contained in the corresponding Cayley ball of radius
$n$. -/
theorem cayleySphere_subset_cayleyBallAt (S : Set G) (g : G) (n : ℕ) :
    cayleySphere S g n ⊆ cayleyBallAt S g n :=
  fun _ hh ↦ hh.le

/-- For a finite unital symmetric generating set $S$, the radius-$0$ Cayley sphere centered at $g$
is `{g}`. -/
theorem cayleySphere_zero {S : Set G} (hS : IsFiniteSymmGenSet S) (g : G) :
    cayleySphere S g 0 = {g} := by
  ext h
  rw [mem_cayleySphere_iff, hS.cayleyWordDist_eq_zero_iff, Set.mem_singleton_iff, eq_comm]

/-- Left-translation covariance $\partial B_S(a g, n) = a \cdot \partial B_S(g, n)$ of
`Group.cayleySphere`. -/
theorem cayleySphere_mul_left (S : Set G) (a g : G) (n : ℕ) :
    cayleySphere S (a * g) n = (a * ·) '' cayleySphere S g n := by
  ext x
  constructor
  · intro hx
    refine ⟨a⁻¹ * x, ?_, mul_inv_cancel_left a x⟩
    rw [mem_cayleySphere_iff, ← cayleyWordDist_mul_left S a g (a⁻¹ * x), mul_inv_cancel_left]
    exact hx
  · rintro ⟨y, hy, rfl⟩
    rw [mem_cayleySphere_iff, cayleyWordDist_mul_left]
    exact hy

/-- Every Cayley sphere over a finite unital symmetric generating set is finite. -/
theorem finite_cayleySphere {S : Set G} (hS : IsFiniteSymmGenSet S) (g : G) (n : ℕ) :
    (cayleySphere S g n).Finite :=
  (finite_cayleyBallAt hS g n).subset (cayleySphere_subset_cayleyBallAt S g n)

/-- Left-translation invariance of Cayley sphere cardinalities. -/
theorem ncard_cayleySphere_mul_left (S : Set G) (a g : G) (n : ℕ) :
    (cayleySphere S (a * g) n).ncard = (cayleySphere S g n).ncard := by
  rw [cayleySphere_mul_left, Set.ncard_image_of_injective _ (mul_right_injective a)]

/-- Every Cayley sphere centered at $g$ has the same cardinality as the Cayley sphere of the same
radius centered at $1$. -/
theorem ncard_cayleySphere_eq_one_center (S : Set G) (g : G) (n : ℕ) :
    (cayleySphere S g n).ncard = (cayleySphere S 1 n).ncard := by
  simpa only [mul_one] using ncard_cayleySphere_mul_left S g 1 n

/-- Discrete geodesic interpolation in the Cayley word metric: for `IsFiniteSymmGenSet S`, any
$x, y \in G$, and any integer $k \le d_S(x, y)$, there exists $z \in G$ at distance $k$ from $x$
and distance $d_S(x, y) - k$ from $y$. -/
theorem exists_mem_cayleySphere_between {S : Set G} (hS : IsFiniteSymmGenSet S) (x y : G) {k : ℕ}
    (hk : k ≤ cayleyWordDist S x y) :
    ∃ z : G, cayleyWordDist S x z = k ∧ cayleyWordDist S z y = cayleyWordDist S x y - k := by
  set d := cayleyWordDist S x y
  have hmem : x⁻¹ * y ∈ cayleyBall S (k + (d - k)) := by
    rw [Nat.add_sub_of_le hk]
    exact hS.mem_cayleyBall_cayleyWordLength (x⁻¹ * y)
  rw [cayleyBall_add] at hmem
  rcases hmem with ⟨u, hu, v, hv, huv⟩
  have h1 : cayleyWordDist S x (x * u) ≤ k := by
    rw [cayleyWordDist_def, inv_mul_cancel_left]
    exact cayleyWordLength_le_of_mem hu
  have h2 : cayleyWordDist S (x * u) y ≤ d - k := by
    have heq : (x * u)⁻¹ * y = v := by
      rw [mul_inv_rev, mul_assoc, ← huv, inv_mul_cancel_left]
    rw [cayleyWordDist_def, heq]
    exact cayleyWordLength_le_of_mem hv
  have htri := hS.cayleyWordDist_triangle x (x * u) y
  exact ⟨x * u, by omega, by omega⟩

/-- In any infinite group equipped with a finite unital symmetric generating set $S$, every Cayley
sphere $\partial B_S(g, n)$ is nonempty. -/
theorem cayleySphere_nonempty_of_infinite [Infinite G] {S : Set G} (hS : IsFiniteSymmGenSet S)
    (g : G) (n : ℕ) : (cayleySphere S g n).Nonempty := by
  obtain ⟨y, hy⟩ := (finite_cayleyBallAt hS g n).infinite_compl.nonempty
  rw [Set.mem_compl_iff, mem_cayleyBallAt_iff, not_le] at hy
  obtain ⟨z, hz, -⟩ := exists_mem_cayleySphere_between hS g y hy.le
  exact ⟨z, hz⟩

/-- In any infinite group with `IsFiniteSymmGenSet S`, if a Cayley ball $B_S(x, m)$ is contained in
$B_S(g, n)$, then its radius satisfies $m \le 2 n$. -/
theorem radius_le_two_mul_of_cayleyBallAt_subset [Infinite G] {S : Set G}
    (hS : IsFiniteSymmGenSet S) {x g : G} {m n : ℕ}
    (hsub : cayleyBallAt S x m ⊆ cayleyBallAt S g n) : m ≤ 2 * n := by
  by_contra! hgt
  have hxg : cayleyWordDist S g x ≤ n := hsub (self_mem_cayleyBallAt S x m)
  obtain ⟨y, hy⟩ := cayleySphere_nonempty_of_infinite hS x (2 * n + 1)
  rw [mem_cayleySphere_iff] at hy
  have hy_mem : y ∈ cayleyBallAt S g n := hsub (by rw [mem_cayleyBallAt_iff, hy]; omega)
  rw [mem_cayleyBallAt_iff] at hy_mem
  have htri := hS.cayleyWordDist_triangle x g y
  rw [hy, hS.cayleyWordDist_comm x g] at htri
  omega

end CayleyBallsAndSpheres

/-! ### The Small Sphere Property -/

section SmallSphereProperty

variable {G : Type*} [Group G]

/-- A subset $S \subseteq G$ satisfies the **small sphere property** if there exists a constant
$c' > 0$ such that $|\partial B_S(g, n)| \le c'\, n^{\lfloor \deg_{\mathrm{poly}}(S) \rfloor - 1}$
for every center $g \in G$ and every radius $n \ge 1$, evaluated via integer powers on $\mathbb{R}$
so that degree $0$ carries exponent $-1$. -/
def HasSmallSphereProperty (S : Set G) : Prop :=
  ∃ c' : ℝ, 0 < c' ∧ ∀ (g : G) (n : ℕ), 1 ≤ n →
    ((cayleySphere S g n).ncard : ℝ) ≤
      c' * (n : ℝ) ^ ((⌊(polynomialGrowthDegree S).toReal⌋₊ : ℤ) - 1)

/-- Unfolding identity for `Group.HasSmallSphereProperty`. -/
theorem hasSmallSphereProperty_def (S : Set G) :
    HasSmallSphereProperty S =
      (∃ c' : ℝ, 0 < c' ∧ ∀ (g : G) (n : ℕ), 1 ≤ n →
        ((cayleySphere S g n).ncard : ℝ) ≤
          c' * (n : ℝ) ^ ((⌊(polynomialGrowthDegree S).toReal⌋₊ : ℤ) - 1)) := by rfl

/-- Unfolding equivalence for `Group.HasSmallSphereProperty`. -/
@[simp, grind =]
theorem hasSmallSphereProperty_iff {S : Set G} :
    HasSmallSphereProperty S ↔
      ∃ c' : ℝ, 0 < c' ∧ ∀ (g : G) (n : ℕ), 1 ≤ n →
        ((cayleySphere S g n).ncard : ℝ) ≤
          c' * (n : ℝ) ^ ((⌊(polynomialGrowthDegree S).toReal⌋₊ : ℤ) - 1) := by rfl

/-- By left-translation invariance of sphere cardinalities, `Group.HasSmallSphereProperty` reduces
to spheres centered at $1 \in G$. -/
theorem hasSmallSphereProperty_iff_cayleySphere_one {S : Set G} :
    HasSmallSphereProperty S ↔
      ∃ c' : ℝ, 0 < c' ∧ ∀ n : ℕ, 1 ≤ n →
        ((cayleySphere S 1 n).ncard : ℝ) ≤
          c' * (n : ℝ) ^ ((⌊(polynomialGrowthDegree S).toReal⌋₊ : ℤ) - 1) := by
  rw [hasSmallSphereProperty_iff]
  refine exists_congr fun c' ↦ and_congr_right fun _ ↦ ⟨fun h n hn ↦ h 1 n hn, fun h g n hn ↦ ?_⟩
  rw [ncard_cayleySphere_eq_one_center]
  exact h n hn

/-- When $1 \le \lfloor \deg_{\mathrm{poly}}(S) \rfloor$, `Group.HasSmallSphereProperty` is
equivalent to the natural-number power bound with exponent
$\lfloor \deg_{\mathrm{poly}}(S) \rfloor - 1 \in \mathbb{N}$. -/
theorem hasSmallSphereProperty_iff_natPow_of_one_le_floor {S : Set G}
    (hd : 1 ≤ ⌊(polynomialGrowthDegree S).toReal⌋₊) :
    HasSmallSphereProperty S ↔
      ∃ c' : ℝ, 0 < c' ∧ ∀ n : ℕ, 1 ≤ n →
        ((cayleySphere S 1 n).ncard : ℝ) ≤
          c' * (n : ℝ) ^ (⌊(polynomialGrowthDegree S).toReal⌋₊ - 1) := by
  rw [hasSmallSphereProperty_iff_cayleySphere_one]
  have hexp : ((⌊(polynomialGrowthDegree S).toReal⌋₊ : ℤ) - 1) =
      ((⌊(polynomialGrowthDegree S).toReal⌋₊ - 1 : ℕ) : ℤ) := by omega
  simp only [hexp, zpow_natCast]

/-- In any infinite group with `IsFiniteSymmGenSet S` and `HasPolynomialGrowthSet S`, one has
$1 \le \lfloor \deg_{\mathrm{poly}}(S) \rfloor$, so `Group.HasSmallSphereProperty` coincides with
the natural-exponent sphere bound. -/
theorem hasSmallSphereProperty_iff_natPow_of_infinite [Infinite G] {S : Set G}
    (hS : IsFiniteSymmGenSet S) (hpoly : HasPolynomialGrowthSet S) :
    HasSmallSphereProperty S ↔
      ∃ c' : ℝ, 0 < c' ∧ ∀ n : ℕ, 1 ≤ n →
        ((cayleySphere S 1 n).ncard : ℝ) ≤
          c' * (n : ℝ) ^ (⌊(polynomialGrowthDegree S).toReal⌋₊ - 1) := by
  refine hasSmallSphereProperty_iff_natPow_of_one_le_floor ?_
  have hne : polynomialGrowthDegree S ≠ ⊤ := polynomialGrowthDegree_ne_top_iff.mpr hpoly
  have h1 : ((1 : ℕ) : ℝ) ≤ (polynomialGrowthDegree S).toReal := by
    simpa using ENNReal.toReal_mono hne (one_le_polynomialGrowthDegree_of_infinite hS)
  exact Nat.le_floor h1

/-- Summing sphere bounds over radii $0 \le k \le n$ shows that for any `IsFiniteSymmGenSet S`,
`HasSmallSphereProperty S` implies `HasPolynomialGrowthSet S`. -/
theorem HasSmallSphereProperty.hasPolynomialGrowthSet {S : Set G} (hS : IsFiniteSymmGenSet S)
    (hsph : HasSmallSphereProperty S) : HasPolynomialGrowthSet S := by
  classical
  obtain ⟨c', hc', hbound⟩ := hasSmallSphereProperty_iff_cayleySphere_one.mp hsph
  set d : ℕ := ⌊(polynomialGrowthDegree S).toReal⌋₊
  refine ⟨1 + c', by linarith, (d + 1 : ℕ), by positivity, fun n hn ↦ ?_⟩
  have hcov : cayleyBall S n ⊆ ⋃ k ∈ Finset.range (n + 1), cayleySphere S 1 k := by
    intro g hg
    rw [← cayleyBallAt_one hS, mem_cayleyBallAt_iff] at hg
    exact Set.mem_biUnion (Finset.mem_range.mpr (Nat.lt_succ_of_le hg)) rfl
  have hle_sum : cayleyGrowth S n ≤ ∑ k ∈ Finset.range (n + 1), (cayleySphere S 1 k).ncard := by
    rw [cayleyGrowth_def, ← cayleyBall_def]
    exact (Set.ncard_le_ncard hcov
      (Finset.finite_toSet (Finset.range (n + 1)) |>.biUnion
        fun k _ ↦ finite_cayleySphere hS 1 k)).trans
      (Finset.set_ncard_biUnion_le (Finset.range (n + 1)) (cayleySphere S 1))
  have hcast : (cayleyGrowth S n : ℝ) ≤
      ((cayleySphere S 1 0).ncard : ℝ) +
        ∑ k ∈ Finset.Icc 1 n, ((cayleySphere S 1 k).ncard : ℝ) := by
    have hsplit : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    have h0 : (0 : ℕ) ∉ Finset.Icc 1 n := by simp
    have hle_real : (cayleyGrowth S n : ℝ) ≤
        ∑ k ∈ Finset.range (n + 1), ((cayleySphere S 1 k).ncard : ℝ) := by exact_mod_cast hle_sum
    rwa [hsplit, Finset.sum_insert h0] at hle_real
  have hzero : ((cayleySphere S 1 0).ncard : ℝ) = 1 := by
    rw [cayleySphere_zero hS 1, Set.ncard_singleton, Nat.cast_one]
  have hterm : ∀ k ∈ Finset.Icc 1 n, ((cayleySphere S 1 k).ncard : ℝ) ≤ c' * (n : ℝ) ^ d := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk.1
    have hkn : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk.2
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk.1
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hzpow : (k : ℝ) ^ ((d : ℤ) - 1) ≤ (n : ℝ) ^ d := by
      calc (k : ℝ) ^ ((d : ℤ) - 1)
          ≤ (k : ℝ) ^ (d : ℤ) := zpow_le_zpow_right₀ hk1 (by omega)
        _ = (k : ℝ) ^ d := zpow_natCast (k : ℝ) d
        _ ≤ (n : ℝ) ^ d := pow_le_pow_left₀ hk_pos.le hkn d
    exact (hbound k hk.1).trans (mul_le_mul_of_nonneg_left hzpow hc'.le)
  have hsum_le : ∑ k ∈ Finset.Icc 1 n, ((cayleySphere S 1 k).ncard : ℝ) ≤
      (n : ℝ) * (c' * (n : ℝ) ^ d) := by
    calc ∑ k ∈ Finset.Icc 1 n, ((cayleySphere S 1 k).ncard : ℝ)
        ≤ ∑ _k ∈ Finset.Icc 1 n, (c' * (n : ℝ) ^ d) := Finset.sum_le_sum hterm
      _ = ((Finset.Icc 1 n).card : ℝ) * (c' * (n : ℝ) ^ d) := by simp
      _ = (n : ℝ) * (c' * (n : ℝ) ^ d) := by rw [Nat.card_Icc, Nat.add_sub_cancel]
  rw [Real.rpow_natCast]
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h1_le : (1 : ℝ) ≤ (n : ℝ) ^ (d + 1) := one_le_pow₀ hn1
  calc (cayleyGrowth S n : ℝ)
      ≤ 1 + (n : ℝ) * (c' * (n : ℝ) ^ d) := by linarith
    _ = 1 + c' * (n : ℝ) ^ (d + 1) := by ring
    _ ≤ (n : ℝ) ^ (d + 1) + c' * (n : ℝ) ^ (d + 1) := by linarith
    _ = (1 + c') * (n : ℝ) ^ (d + 1) := by ring

/-- Every finite group equipped with a finite unital symmetric generating set satisfies
`Group.HasSmallSphereProperty`. -/
theorem hasSmallSphereProperty_of_finite [Finite G] {S : Set G} (hS : IsFiniteSymmGenSet S) :
    HasSmallSphereProperty S := by
  rw [hasSmallSphereProperty_iff_cayleySphere_one, polynomialGrowthDegree_eq_zero_of_finite]
  simp only [ENNReal.toReal_zero, Nat.floor_zero, CharP.cast_eq_zero, zero_sub]
  refine ⟨(Nat.card G : ℝ) ^ 2 + 1, by positivity, fun n hn ↦ ?_⟩
  by_cases hcard : n < Nat.card G
  · have hle_card : (cayleySphere S 1 n).ncard ≤ Nat.card G := by
      have hsub : cayleySphere S 1 n ⊆ Set.univ := Set.subset_univ _
      simpa [Set.ncard_univ] using Set.ncard_le_ncard hsub Set.finite_univ
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hn_le : (n : ℝ) ≤ (Nat.card G : ℝ) := by exact_mod_cast hcard.le
    rw [zpow_neg_one, ← div_eq_mul_inv, le_div_iff₀ hn_pos]
    have hmul : ((cayleySphere S 1 n).ncard : ℝ) * (n : ℝ) ≤ (Nat.card G : ℝ) ^ 2 := by
      calc ((cayleySphere S 1 n).ncard : ℝ) * (n : ℝ)
          ≤ (Nat.card G : ℝ) * (Nat.card G : ℝ) :=
            mul_le_mul (by exact_mod_cast hle_card) hn_le hn_pos.le (by positivity)
        _ = (Nat.card G : ℝ) ^ 2 := (sq (Nat.card G : ℝ)).symm
    linarith
  · push Not at hcard
    have hempty : cayleySphere S 1 n = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      intro g hg
      rw [mem_cayleySphere_iff] at hg
      have hex : ∀ k : Fin (n + 1), ∃ z : G, cayleyWordDist S 1 z = k.val := fun k ↦ by
        obtain ⟨z, hz, -⟩ :=
          exists_mem_cayleySphere_between hS 1 g (k := k.val) (by have := k.isLt; omega)
        exact ⟨z, hz⟩
      choose f hf using hex
      have hinj : Function.Injective f := fun i j hij ↦ Fin.ext <| by
        rw [← hf i, ← hf j, hij]
      have hle := Nat.card_le_card_of_injective f hinj
      rw [Nat.card_fin] at hle
      omega
    rw [hempty, Set.ncard_empty, Nat.cast_zero]
    positivity

/-- Exact Cayley word length on `Multiplicative ℤ` over `Group.intSymmGenSet`. -/
@[simp]
theorem cayleyWordLength_intSymmGenSet (x : Multiplicative ℤ) :
    cayleyWordLength intSymmGenSet x = (Multiplicative.toAdd x).natAbs := by
  have hmem_ball : ∀ (n : ℕ) (y : Multiplicative ℤ),
      y ∈ cayleyBall intSymmGenSet n → (Multiplicative.toAdd y).natAbs ≤ n := by
    intro n
    induction n with
    | zero =>
      intro y hy
      rw [cayleyBall_zero, Set.mem_singleton_iff] at hy
      subst hy; simp
    | succ n ih =>
      intro y hy
      rw [cayleyBall_succ] at hy
      rcases hy with ⟨u, hu, s, hs, rfl⟩
      have hu' := ih u hu
      have hs' : (Multiplicative.toAdd s).natAbs ≤ 1 := by
        rcases mem_intSymmGenSet_iff.mp hs with rfl | rfl | rfl <;> simp
      rw [toAdd_mul]
      omega
  refine le_antisymm ?_
    (hmem_ball _ x (isFiniteSymmGenSet_intSymmGenSet.mem_cayleyBall_cayleyWordLength x))
  apply cayleyWordLength_le_of_mem
  set a : ℤ := Multiplicative.toAdd x
  by_cases ha : 0 ≤ a
  · have hx_eq : (Multiplicative.ofAdd (1 : ℤ)) ^ a.natAbs = x :=
      Multiplicative.toAdd.injective
        (by rw [toAdd_pow, toAdd_ofAdd, nsmul_one, Int.natAbs_of_nonneg ha])
    rw [← hx_eq, cayleyBall_def]
    exact Set.pow_mem_pow (mem_intSymmGenSet_iff.mpr (Or.inl rfl))
  · have hx_eq : (Multiplicative.ofAdd (-1 : ℤ)) ^ a.natAbs = x :=
      Multiplicative.toAdd.injective (by
        rw [toAdd_pow, toAdd_ofAdd, nsmul_eq_mul, Int.ofNat_natAbs_of_nonpos (by omega)]
        change -a * -1 = a; ring)
    rw [← hx_eq, cayleyBall_def]
    exact Set.pow_mem_pow (mem_intSymmGenSet_iff.mpr (Or.inr (Or.inl rfl)))

/-- Exact Cayley word distance on `Multiplicative ℤ` over `Group.intSymmGenSet`. -/
@[simp]
theorem cayleyWordDist_intSymmGenSet (x y : Multiplicative ℤ) :
    cayleyWordDist intSymmGenSet x y =
      (Multiplicative.toAdd y - Multiplicative.toAdd x).natAbs := by
  rw [cayleyWordDist_def, cayleyWordLength_intSymmGenSet, toAdd_mul, toAdd_inv, ← sub_eq_neg_add]

/-- Interval characterization of translated Cayley balls on `Multiplicative ℤ` over
`Group.intSymmGenSet`. -/
theorem mem_cayleyBallAt_intSymmGenSet_iff {g x : Multiplicative ℤ} {n : ℕ} :
    x ∈ cayleyBallAt intSymmGenSet g n ↔
      Multiplicative.toAdd x ∈
        Set.Icc (Multiplicative.toAdd g - (n : ℤ)) (Multiplicative.toAdd g + (n : ℤ)) := by
  rw [mem_cayleyBallAt_iff, cayleyWordDist_intSymmGenSet, Set.mem_Icc]
  omega

/-- For $n \ge 1$, the Cayley sphere of radius $n$ centered at $1$ in `Multiplicative ℤ` over
`Group.intSymmGenSet` consists of the two endpoints `ofAdd n` and `ofAdd (-n)`. -/
theorem cayleySphere_intSymmGenSet_succ (n : ℕ) :
    cayleySphere intSymmGenSet 1 (n + 1) =
      {Multiplicative.ofAdd ((n + 1 : ℕ) : ℤ), Multiplicative.ofAdd (-((n + 1 : ℕ) : ℤ))} := by
  ext x
  rw [mem_cayleySphere_iff, cayleyWordDist_one_left, cayleyWordLength_intSymmGenSet,
    Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hx
    have hcases : Multiplicative.toAdd x = ((n + 1 : ℕ) : ℤ) ∨
        Multiplicative.toAdd x = -((n + 1 : ℕ) : ℤ) := by omega
    rcases hcases with h1 | h2
    · left; exact Multiplicative.toAdd.injective (by simpa using h1)
    · right; exact Multiplicative.toAdd.injective (by simpa using h2)
  · rintro (rfl | rfl) <;> (simp only [toAdd_ofAdd]; omega)

/-- Every positive-radius Cayley sphere in `Multiplicative ℤ` over `Group.intSymmGenSet` has
cardinality $2$. -/
theorem ncard_cayleySphere_intSymmGenSet_of_one_le {g : Multiplicative ℤ} {n : ℕ} (hn : 1 ≤ n) :
    (cayleySphere intSymmGenSet g n).ncard = 2 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm 1 k, ncard_cayleySphere_eq_one_center, cayleySphere_intSymmGenSet_succ]
  refine Set.ncard_pair fun h ↦ ?_
  have h' : ((k + 1 : ℕ) : ℤ) = -((k + 1 : ℕ) : ℤ) := by
    simpa using congrArg Multiplicative.toAdd h
  omega

/-- `Group.intSymmGenSet` on `Multiplicative ℤ` satisfies `Group.HasSmallSphereProperty`. -/
theorem hasSmallSphereProperty_intSymmGenSet : HasSmallSphereProperty intSymmGenSet := by
  rw [hasSmallSphereProperty_iff_cayleySphere_one, polynomialGrowthDegree_intSymmGenSet]
  simp only [ENNReal.toReal_one, Nat.floor_one, Nat.cast_one, sub_self, zpow_zero, mul_one]
  refine ⟨2, by positivity, fun n hn ↦ ?_⟩
  rw [ncard_cayleySphere_intSymmGenSet_of_one_le hn]
  norm_num

/-- `Group.freeGroupFin2SymmGenSet` on `FreeGroup (Fin 2)` fails `Group.HasSmallSphereProperty`. -/
theorem not_hasSmallSphereProperty_freeGroupFin2SymmGenSet :
    ¬ HasSmallSphereProperty freeGroupFin2SymmGenSet :=
  fun h ↦ not_hasPolynomialGrowthSet_freeGroupFin2SymmGenSet
    (h.hasPolynomialGrowthSet isFiniteSymmGenSet_freeGroupFin2SymmGenSet)

end SmallSphereProperty

/-! ### Cayley Ball-Gap Ratios, Ball-Overlap Ratios, and the Small Gap Property -/

section SmallGapProperty

variable {G : Type*} [Group G]

private lemma isGreatest_csSup_of_finite {U : Set ℝ} (hfin : U.Finite) (hne : U.Nonempty) :
    IsGreatest U (sSup U) := by
  let F : Finset ℝ := hfin.toFinset
  have hneF : F.Nonempty := hfin.toFinset_nonempty.mpr hne
  have hgreat := Finset.isGreatest_max' F hneF
  rwa [← hneF.csSup_eq_max', hfin.coe_toFinset] at hgreat

/-- Relative volume ratio of the largest Cayley ball contained in $B_S(g, n)$ and disjoint from
$A \subseteq G$, guarded with $0$ when $B_S(g, n) \subseteq A$. -/
noncomputable def cayleyBallGapRatio (S : Set G) (A : Set G) (g : G) (n : ℕ) : ℝ :=
  sSup ({0} ∪ {r : ℝ | ∃ x : G, ∃ m : ℕ,
    cayleyBallAt S x m ⊆ cayleyBallAt S g n ∧ Disjoint (cayleyBallAt S x m) A ∧
      r = (cayleyGrowth S m : ℝ) / (cayleyGrowth S n : ℝ)})

/-- Unfolding identity for `Group.cayleyBallGapRatio`. -/
theorem cayleyBallGapRatio_def (S : Set G) (A : Set G) (g : G) (n : ℕ) :
    cayleyBallGapRatio S A g n =
      sSup ({0} ∪ {r : ℝ | ∃ x : G, ∃ m : ℕ,
        cayleyBallAt S x m ⊆ cayleyBallAt S g n ∧ Disjoint (cayleyBallAt S x m) A ∧
          r = (cayleyGrowth S m : ℝ) / (cayleyGrowth S n : ℝ)}) := by rfl

/-- `Group.cayleyBallGapRatio` is always nonnegative. -/
theorem cayleyBallGapRatio_nonneg (S : Set G) (A : Set G) (g : G) (n : ℕ) :
    0 ≤ cayleyBallGapRatio S A g n := by
  rw [cayleyBallGapRatio_def]
  by_cases hbdd : BddAbove ({0} ∪ {r : ℝ | ∃ x : G, ∃ m : ℕ,
      cayleyBallAt S x m ⊆ cayleyBallAt S g n ∧ Disjoint (cayleyBallAt S x m) A ∧
        r = (cayleyGrowth S m : ℝ) / (cayleyGrowth S n : ℝ)})
  · exact le_csSup hbdd (Set.mem_union_left _ (Set.mem_singleton 0))
  · rw [Real.sSup_of_not_bddAbove hbdd]

private lemma bddAbove_cayleyBallGapRatio_union {S : Set G} (hS : IsFiniteSymmGenSet S) (A : Set G)
    (g : G) (n : ℕ) :
    BddAbove ({0} ∪ {r : ℝ | ∃ x : G, ∃ m : ℕ,
      cayleyBallAt S x m ⊆ cayleyBallAt S g n ∧ Disjoint (cayleyBallAt S x m) A ∧
        r = (cayleyGrowth S m : ℝ) / (cayleyGrowth S n : ℝ)}) := by
  refine ⟨1, fun r hr ↦ ?_⟩
  rcases hr with hr0 | ⟨x, m, hsub, -, rfl⟩
  · rw [Set.mem_singleton_iff] at hr0; linarith
  · have hcard : cayleyGrowth S m ≤ cayleyGrowth S n := by
      rw [← ncard_cayleyBallAt_eq_cayleyGrowth hS x m,
        ← ncard_cayleyBallAt_eq_cayleyGrowth hS g n]
      exact Set.ncard_le_ncard hsub (finite_cayleyBallAt hS g n)
    have hpos : (0 : ℝ) < (cayleyGrowth S n : ℝ) := by
      exact_mod_cast one_le_cayleyGrowth hS.finite hS.one_mem n
    exact (div_le_one hpos).mpr (by exact_mod_cast hcard)

/-- For `IsFiniteSymmGenSet S`, `cayleyBallGapRatio S A g n ≤ 1`. -/
theorem cayleyBallGapRatio_le_one {S : Set G} (hS : IsFiniteSymmGenSet S) (A : Set G) (g : G)
    (n : ℕ) : cayleyBallGapRatio S A g n ≤ 1 := by
  rw [cayleyBallGapRatio_def]
  refine csSup_le ⟨0, Set.mem_union_left _ (Set.mem_singleton 0)⟩ fun r hr ↦ ?_
  rcases hr with hr0 | ⟨x, m, hsub, -, rfl⟩
  · rw [Set.mem_singleton_iff] at hr0; linarith
  · have hcard : cayleyGrowth S m ≤ cayleyGrowth S n := by
      rw [← ncard_cayleyBallAt_eq_cayleyGrowth hS x m,
        ← ncard_cayleyBallAt_eq_cayleyGrowth hS g n]
      exact Set.ncard_le_ncard hsub (finite_cayleyBallAt hS g n)
    have hpos : (0 : ℝ) < (cayleyGrowth S n : ℝ) := by
      exact_mod_cast one_le_cayleyGrowth hS.finite hS.one_mem n
    exact (div_le_one hpos).mpr (by exact_mod_cast hcard)

/-- For `IsFiniteSymmGenSet S`, `cayleyBallGapRatio S A g n = 0` if and only if
`cayleyBallAt S g n ⊆ A`. -/
theorem cayleyBallGapRatio_eq_zero_iff {S : Set G} (hS : IsFiniteSymmGenSet S) {A : Set G} {g : G}
    {n : ℕ} : cayleyBallGapRatio S A g n = 0 ↔ cayleyBallAt S g n ⊆ A := by
  constructor
  · intro hzero x hx
    by_contra hxA
    have hmem : (cayleyGrowth S 0 : ℝ) / (cayleyGrowth S n : ℝ) ∈
        ({0} ∪ {r : ℝ | ∃ y : G, ∃ m : ℕ,
          cayleyBallAt S y m ⊆ cayleyBallAt S g n ∧ Disjoint (cayleyBallAt S y m) A ∧
            r = (cayleyGrowth S m : ℝ) / (cayleyGrowth S n : ℝ)}) := by
      refine Set.mem_union_right _ ⟨x, 0, ?_, ?_, rfl⟩
      · rw [cayleyBallAt_zero hS x, Set.singleton_subset_iff]; exact hx
      · rw [cayleyBallAt_zero hS x, Set.disjoint_singleton_left]; exact hxA
    have hle : (cayleyGrowth S 0 : ℝ) / (cayleyGrowth S n : ℝ) ≤ cayleyBallGapRatio S A g n :=
      le_csSup (bddAbove_cayleyBallGapRatio_union hS A g n) hmem
    have hpos : 0 < (cayleyGrowth S 0 : ℝ) / (cayleyGrowth S n : ℝ) := by
      rw [cayleyGrowth_zero, Nat.cast_one]
      exact one_div_pos.mpr (by exact_mod_cast one_le_cayleyGrowth hS.finite hS.one_mem n)
    linarith
  · intro hsub
    have hempty : {r : ℝ | ∃ x : G, ∃ m : ℕ,
        cayleyBallAt S x m ⊆ cayleyBallAt S g n ∧ Disjoint (cayleyBallAt S x m) A ∧
          r = (cayleyGrowth S m : ℝ) / (cayleyGrowth S n : ℝ)} = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      rintro r ⟨x, m, hxm, hdisj, -⟩
      exact Set.disjoint_left.mp hdisj (self_mem_cayleyBallAt S x m)
        (hsub (hxm (self_mem_cayleyBallAt S x m)))
    rw [cayleyBallGapRatio_def, hempty, Set.union_empty, csSup_singleton]

/-- In any infinite group with `IsFiniteSymmGenSet S`, the set of non-trivial gap ratios inside
$B_S(g, n)$ is finite because every witness radius satisfies $m \le 2 n$. -/
theorem finite_cayleyBallGapRatio_set [Infinite G] {S : Set G} (hS : IsFiniteSymmGenSet S)
    (A : Set G) (g : G) (n : ℕ) :
    {r : ℝ | ∃ x : G, ∃ m : ℕ,
      cayleyBallAt S x m ⊆ cayleyBallAt S g n ∧ Disjoint (cayleyBallAt S x m) A ∧
        r = (cayleyGrowth S m : ℝ) / (cayleyGrowth S n : ℝ)}.Finite := by
  refine ((Set.finite_Iic (2 * n)).image
    (fun m : ℕ ↦ (cayleyGrowth S m : ℝ) / (cayleyGrowth S n : ℝ))).subset ?_
  rintro r ⟨x, m, hsub, -, rfl⟩
  exact ⟨m, radius_le_two_mul_of_cayleyBallAt_subset hS hsub, rfl⟩

/-- In any infinite group with `IsFiniteSymmGenSet S`, whenever $B_S(g, n) \not\subseteq A$,
`cayleyBallGapRatio S A g n` is the greatest element of the set of admissible gap-ball volume
ratios. -/
theorem isGreatest_cayleyBallGapRatio [Infinite G] {S : Set G} (hS : IsFiniteSymmGenSet S)
    {A : Set G} {g : G} {n : ℕ} (hnot : ¬ cayleyBallAt S g n ⊆ A) :
    IsGreatest {r : ℝ | ∃ x : G, ∃ m : ℕ,
      cayleyBallAt S x m ⊆ cayleyBallAt S g n ∧ Disjoint (cayleyBallAt S x m) A ∧
        r = (cayleyGrowth S m : ℝ) / (cayleyGrowth S n : ℝ)}
      (cayleyBallGapRatio S A g n) := by
  set R := {r : ℝ | ∃ x : G, ∃ m : ℕ,
    cayleyBallAt S x m ⊆ cayleyBallAt S g n ∧ Disjoint (cayleyBallAt S x m) A ∧
      r = (cayleyGrowth S m : ℝ) / (cayleyGrowth S n : ℝ)}
  have hfin_union : ({0} ∪ R).Finite :=
    (Set.finite_singleton 0).union (finite_cayleyBallGapRatio_set hS A g n)
  have hgreat_union : IsGreatest ({0} ∪ R) (cayleyBallGapRatio S A g n) := by
    rw [cayleyBallGapRatio_def]
    exact isGreatest_csSup_of_finite hfin_union ⟨0, Set.mem_union_left _ (Set.mem_singleton 0)⟩
  have hne_zero : cayleyBallGapRatio S A g n ≠ 0 :=
    fun h0 ↦ hnot ((cayleyBallGapRatio_eq_zero_iff hS).mp h0)
  refine ⟨?_, fun r hr ↦ hgreat_union.2 (Set.mem_union_right _ hr)⟩
  rcases hgreat_union.1 with h0 | hR
  · rw [Set.mem_singleton_iff] at h0; exact absurd h0 hne_zero
  · exact hR

/-- Relative volume ratio of the largest Cayley ball contained in the intersection
$B_S(g_1, n_1) \cap B_S(g_2, n_2)$, normalized by $\gamma_{G, S}(n_1)$ and guarded with $0$ when
the intersection is empty. -/
noncomputable def cayleyBallOverlapRatio (S : Set G) (g₁ : G) (n₁ : ℕ) (g₂ : G) (n₂ : ℕ) : ℝ :=
  sSup ({0} ∪ {r : ℝ | ∃ x : G, ∃ m : ℕ,
    cayleyBallAt S x m ⊆ cayleyBallAt S g₁ n₁ ∩ cayleyBallAt S g₂ n₂ ∧
      r = (cayleyGrowth S m : ℝ) / (cayleyGrowth S n₁ : ℝ)})

/-- Unfolding identity for `Group.cayleyBallOverlapRatio`. -/
theorem cayleyBallOverlapRatio_def (S : Set G) (g₁ : G) (n₁ : ℕ) (g₂ : G) (n₂ : ℕ) :
    cayleyBallOverlapRatio S g₁ n₁ g₂ n₂ =
      sSup ({0} ∪ {r : ℝ | ∃ x : G, ∃ m : ℕ,
        cayleyBallAt S x m ⊆ cayleyBallAt S g₁ n₁ ∩ cayleyBallAt S g₂ n₂ ∧
          r = (cayleyGrowth S m : ℝ) / (cayleyGrowth S n₁ : ℝ)}) := by rfl

/-- `Group.cayleyBallOverlapRatio` is always nonnegative. -/
theorem cayleyBallOverlapRatio_nonneg (S : Set G) (g₁ : G) (n₁ : ℕ) (g₂ : G) (n₂ : ℕ) :
    0 ≤ cayleyBallOverlapRatio S g₁ n₁ g₂ n₂ := by
  rw [cayleyBallOverlapRatio_def]
  by_cases hbdd : BddAbove ({0} ∪ {r : ℝ | ∃ x : G, ∃ m : ℕ,
      cayleyBallAt S x m ⊆ cayleyBallAt S g₁ n₁ ∩ cayleyBallAt S g₂ n₂ ∧
        r = (cayleyGrowth S m : ℝ) / (cayleyGrowth S n₁ : ℝ)})
  · exact le_csSup hbdd (Set.mem_union_left _ (Set.mem_singleton 0))
  · rw [Real.sSup_of_not_bddAbove hbdd]

private lemma bddAbove_cayleyBallOverlapRatio_union {S : Set G} (hS : IsFiniteSymmGenSet S)
    (g₁ : G) (n₁ : ℕ) (g₂ : G) (n₂ : ℕ) :
    BddAbove ({0} ∪ {r : ℝ | ∃ x : G, ∃ m : ℕ,
      cayleyBallAt S x m ⊆ cayleyBallAt S g₁ n₁ ∩ cayleyBallAt S g₂ n₂ ∧
        r = (cayleyGrowth S m : ℝ) / (cayleyGrowth S n₁ : ℝ)}) := by
  refine ⟨1, fun r hr ↦ ?_⟩
  rcases hr with hr0 | ⟨x, m, hsub, rfl⟩
  · rw [Set.mem_singleton_iff] at hr0; linarith
  · have hcard : cayleyGrowth S m ≤ cayleyGrowth S n₁ := by
      rw [← ncard_cayleyBallAt_eq_cayleyGrowth hS x m,
        ← ncard_cayleyBallAt_eq_cayleyGrowth hS g₁ n₁]
      exact Set.ncard_le_ncard (hsub.trans Set.inter_subset_left) (finite_cayleyBallAt hS g₁ n₁)
    have hpos : (0 : ℝ) < (cayleyGrowth S n₁ : ℝ) := by
      exact_mod_cast one_le_cayleyGrowth hS.finite hS.one_mem n₁
    exact (div_le_one hpos).mpr (by exact_mod_cast hcard)

/-- For `IsFiniteSymmGenSet S`, `cayleyBallOverlapRatio S g₁ n₁ g₂ n₂ ≤ 1`. -/
theorem cayleyBallOverlapRatio_le_one {S : Set G} (hS : IsFiniteSymmGenSet S) (g₁ : G) (n₁ : ℕ)
    (g₂ : G) (n₂ : ℕ) : cayleyBallOverlapRatio S g₁ n₁ g₂ n₂ ≤ 1 := by
  rw [cayleyBallOverlapRatio_def]
  refine csSup_le ⟨0, Set.mem_union_left _ (Set.mem_singleton 0)⟩ fun r hr ↦ ?_
  rcases hr with hr0 | ⟨x, m, hsub, rfl⟩
  · rw [Set.mem_singleton_iff] at hr0; linarith
  · have hcard : cayleyGrowth S m ≤ cayleyGrowth S n₁ := by
      rw [← ncard_cayleyBallAt_eq_cayleyGrowth hS x m,
        ← ncard_cayleyBallAt_eq_cayleyGrowth hS g₁ n₁]
      exact Set.ncard_le_ncard (hsub.trans Set.inter_subset_left) (finite_cayleyBallAt hS g₁ n₁)
    have hpos : (0 : ℝ) < (cayleyGrowth S n₁ : ℝ) := by
      exact_mod_cast one_le_cayleyGrowth hS.finite hS.one_mem n₁
    exact (div_le_one hpos).mpr (by exact_mod_cast hcard)

/-- For `IsFiniteSymmGenSet S`, the self-overlap ratio of any Cayley ball $B_S(g, n)$ equals
$1$. -/
theorem cayleyBallOverlapRatio_self {S : Set G} (hS : IsFiniteSymmGenSet S) (g : G) (n : ℕ) :
    cayleyBallOverlapRatio S g n g n = 1 := by
  refine le_antisymm (cayleyBallOverlapRatio_le_one hS g n g n) ?_
  have hpos : (0 : ℝ) < (cayleyGrowth S n : ℝ) := by
    exact_mod_cast one_le_cayleyGrowth hS.finite hS.one_mem n
  have hmem : (1 : ℝ) ∈ ({0} ∪ {r : ℝ | ∃ x : G, ∃ m : ℕ,
      cayleyBallAt S x m ⊆ cayleyBallAt S g n ∩ cayleyBallAt S g n ∧
        r = (cayleyGrowth S m : ℝ) / (cayleyGrowth S n : ℝ)}) :=
    Set.mem_union_right _ ⟨g, n, by simp, (div_self hpos.ne').symm⟩
  exact le_csSup (bddAbove_cayleyBallOverlapRatio_union hS g n g n) hmem

/-- For `IsFiniteSymmGenSet S`, `cayleyBallOverlapRatio S g₁ n₁ g₂ n₂ = 0` if and only if
$B_S(g_1, n_1)$ and $B_S(g_2, n_2)$ are disjoint. -/
theorem cayleyBallOverlapRatio_eq_zero_iff {S : Set G} (hS : IsFiniteSymmGenSet S) {g₁ : G}
    {n₁ : ℕ} {g₂ : G} {n₂ : ℕ} :
    cayleyBallOverlapRatio S g₁ n₁ g₂ n₂ = 0 ↔
      Disjoint (cayleyBallAt S g₁ n₁) (cayleyBallAt S g₂ n₂) := by
  constructor
  · intro hzero
    rw [Set.disjoint_iff_inter_eq_empty, Set.eq_empty_iff_forall_notMem]
    intro x hx
    have hmem : (cayleyGrowth S 0 : ℝ) / (cayleyGrowth S n₁ : ℝ) ∈
        ({0} ∪ {r : ℝ | ∃ y : G, ∃ m : ℕ,
          cayleyBallAt S y m ⊆ cayleyBallAt S g₁ n₁ ∩ cayleyBallAt S g₂ n₂ ∧
            r = (cayleyGrowth S m : ℝ) / (cayleyGrowth S n₁ : ℝ)}) := by
      refine Set.mem_union_right _ ⟨x, 0, ?_, rfl⟩
      rw [cayleyBallAt_zero hS x, Set.singleton_subset_iff]
      exact hx
    have hle := le_csSup (bddAbove_cayleyBallOverlapRatio_union hS g₁ n₁ g₂ n₂) hmem
    have hpos : 0 < (cayleyGrowth S 0 : ℝ) / (cayleyGrowth S n₁ : ℝ) := by
      rw [cayleyGrowth_zero, Nat.cast_one]
      exact one_div_pos.mpr (by exact_mod_cast one_le_cayleyGrowth hS.finite hS.one_mem n₁)
    change (cayleyGrowth S 0 : ℝ) / (cayleyGrowth S n₁ : ℝ) ≤
      cayleyBallOverlapRatio S g₁ n₁ g₂ n₂ at hle
    linarith
  · intro hdisj
    have hempty : {r : ℝ | ∃ x : G, ∃ m : ℕ,
        cayleyBallAt S x m ⊆ cayleyBallAt S g₁ n₁ ∩ cayleyBallAt S g₂ n₂ ∧
          r = (cayleyGrowth S m : ℝ) / (cayleyGrowth S n₁ : ℝ)} = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      rintro r ⟨x, m, hsub, -⟩
      have hx := hsub (self_mem_cayleyBallAt S x m)
      exact Set.disjoint_left.mp hdisj hx.1 hx.2
    rw [cayleyBallOverlapRatio_def, hempty, Set.union_empty, csSup_singleton]

/-- In any infinite group with `IsFiniteSymmGenSet S`, the set of admissible overlap-ball volume
ratios inside $B_S(g_1, n_1) \cap B_S(g_2, n_2)$ is finite. -/
theorem finite_cayleyBallOverlapRatio_set [Infinite G] {S : Set G} (hS : IsFiniteSymmGenSet S)
    (g₁ : G) (n₁ : ℕ) (g₂ : G) (n₂ : ℕ) :
    {r : ℝ | ∃ x : G, ∃ m : ℕ,
      cayleyBallAt S x m ⊆ cayleyBallAt S g₁ n₁ ∩ cayleyBallAt S g₂ n₂ ∧
        r = (cayleyGrowth S m : ℝ) / (cayleyGrowth S n₁ : ℝ)}.Finite := by
  refine ((Set.finite_Iic (2 * n₁)).image
    (fun m : ℕ ↦ (cayleyGrowth S m : ℝ) / (cayleyGrowth S n₁ : ℝ))).subset ?_
  rintro r ⟨x, m, hsub, rfl⟩
  exact ⟨m, radius_le_two_mul_of_cayleyBallAt_subset hS (hsub.trans Set.inter_subset_left), rfl⟩

/-- In any infinite group with `IsFiniteSymmGenSet S`, whenever
$B_S(g_1, n_1) \cap B_S(g_2, n_2)$ is nonempty, `cayleyBallOverlapRatio S g₁ n₁ g₂ n₂` is the
greatest element of the set of admissible overlap-ball volume ratios. -/
theorem isGreatest_cayleyBallOverlapRatio [Infinite G] {S : Set G} (hS : IsFiniteSymmGenSet S)
    {g₁ : G} {n₁ : ℕ} {g₂ : G} {n₂ : ℕ}
    (hne : (cayleyBallAt S g₁ n₁ ∩ cayleyBallAt S g₂ n₂).Nonempty) :
    IsGreatest {r : ℝ | ∃ x : G, ∃ m : ℕ,
      cayleyBallAt S x m ⊆ cayleyBallAt S g₁ n₁ ∩ cayleyBallAt S g₂ n₂ ∧
        r = (cayleyGrowth S m : ℝ) / (cayleyGrowth S n₁ : ℝ)}
      (cayleyBallOverlapRatio S g₁ n₁ g₂ n₂) := by
  set R := {r : ℝ | ∃ x : G, ∃ m : ℕ,
    cayleyBallAt S x m ⊆ cayleyBallAt S g₁ n₁ ∩ cayleyBallAt S g₂ n₂ ∧
      r = (cayleyGrowth S m : ℝ) / (cayleyGrowth S n₁ : ℝ)}
  have hfin_union : ({0} ∪ R).Finite :=
    (Set.finite_singleton 0).union (finite_cayleyBallOverlapRatio_set hS g₁ n₁ g₂ n₂)
  have hgreat_union : IsGreatest ({0} ∪ R) (cayleyBallOverlapRatio S g₁ n₁ g₂ n₂) := by
    rw [cayleyBallOverlapRatio_def]
    exact isGreatest_csSup_of_finite hfin_union ⟨0, Set.mem_union_left _ (Set.mem_singleton 0)⟩
  have hne_zero : cayleyBallOverlapRatio S g₁ n₁ g₂ n₂ ≠ 0 := by
    intro h0
    have hdisj := (cayleyBallOverlapRatio_eq_zero_iff hS).mp h0
    obtain ⟨x, hx1, hx2⟩ := hne
    exact Set.disjoint_left.mp hdisj hx1 hx2
  refine ⟨?_, fun r hr ↦ hgreat_union.2 (Set.mem_union_right _ hr)⟩
  rcases hgreat_union.1 with h0 | hR
  · rw [Set.mem_singleton_iff] at h0; exact absurd h0 hne_zero
  · exact hR

/-- Worst-case ball-overlap ratio $\eta_{G, S}(\delta, n)$ across all pairs of Cayley balls
$B_S(g_1, n_1)$ and $B_S(g_2, n_2)$ with $\gamma_{G, S}(n_1) > n$ and gap ratio strictly below
$\delta$, guarded with $1$. -/
noncomputable def smallGapEta (S : Set G) (δ : ℝ) (n : ℕ) : ℝ :=
  sInf ({1} ∪ {r : ℝ | ∃ g₁ : G, ∃ n₁ : ℕ, ∃ g₂ : G, ∃ n₂ : ℕ,
    n < cayleyGrowth S n₁ ∧ cayleyBallGapRatio S (cayleyBallAt S g₂ n₂) g₁ n₁ < δ ∧
      r = cayleyBallOverlapRatio S g₁ n₁ g₂ n₂})

/-- Unfolding identity for `Group.smallGapEta`. -/
theorem smallGapEta_def (S : Set G) (δ : ℝ) (n : ℕ) :
    smallGapEta S δ n =
      sInf ({1} ∪ {r : ℝ | ∃ g₁ : G, ∃ n₁ : ℕ, ∃ g₂ : G, ∃ n₂ : ℕ,
        n < cayleyGrowth S n₁ ∧ cayleyBallGapRatio S (cayleyBallAt S g₂ n₂) g₁ n₁ < δ ∧
          r = cayleyBallOverlapRatio S g₁ n₁ g₂ n₂}) := by rfl

private lemma bddBelow_smallGapEta_union (S : Set G) (δ : ℝ) (n : ℕ) :
    BddBelow ({1} ∪ {r : ℝ | ∃ g₁ : G, ∃ n₁ : ℕ, ∃ g₂ : G, ∃ n₂ : ℕ,
      n < cayleyGrowth S n₁ ∧ cayleyBallGapRatio S (cayleyBallAt S g₂ n₂) g₁ n₁ < δ ∧
        r = cayleyBallOverlapRatio S g₁ n₁ g₂ n₂}) := by
  refine ⟨0, fun r hr ↦ ?_⟩
  rcases hr with hr1 | ⟨g₁, n₁, g₂, n₂, -, -, rfl⟩
  · rw [Set.mem_singleton_iff] at hr1; linarith
  · exact cayleyBallOverlapRatio_nonneg S g₁ n₁ g₂ n₂

/-- `Group.smallGapEta` is always nonnegative. -/
theorem smallGapEta_nonneg (S : Set G) (δ : ℝ) (n : ℕ) : 0 ≤ smallGapEta S δ n := by
  rw [smallGapEta_def]
  refine le_csInf ⟨1, Set.mem_union_left _ (Set.mem_singleton 1)⟩ fun r hr ↦ ?_
  rcases hr with hr1 | ⟨g₁, n₁, g₂, n₂, -, -, rfl⟩
  · rw [Set.mem_singleton_iff] at hr1; linarith
  · exact cayleyBallOverlapRatio_nonneg S g₁ n₁ g₂ n₂

/-- `Group.smallGapEta` is always bounded above by $1$. -/
theorem smallGapEta_le_one (S : Set G) (δ : ℝ) (n : ℕ) : smallGapEta S δ n ≤ 1 :=
  csInf_le (bddBelow_smallGapEta_union S δ n) (Set.mem_union_left _ (Set.mem_singleton 1))

/-- For fixed $S$ and $\delta$, `n ↦ smallGapEta S δ n` is monotone nondecreasing. -/
theorem monotone_smallGapEta (S : Set G) (δ : ℝ) : Monotone (smallGapEta S δ) := by
  intro m n hmn
  refine csInf_le_csInf (bddBelow_smallGapEta_union S δ m)
    ⟨1, Set.mem_union_left _ (Set.mem_singleton 1)⟩ ?_
  intro r hr
  rcases hr with hr1 | ⟨g₁, n₁, g₂, n₂, hgt, hgap, rfl⟩
  · exact Set.mem_union_left _ hr1
  · exact Set.mem_union_right _ ⟨g₁, n₁, g₂, n₂, lt_of_le_of_lt hmn hgt, hgap, rfl⟩

/-- Because `smallGapEta S δ` is monotone and bounded above by $1$, it converges as $n \to \infty$
to its supremum $\sup_{n \in \mathbb{N}} \eta_{G, S}(\delta, n)$. -/
theorem tendsto_smallGapEta_atTop (S : Set G) (δ : ℝ) :
    Tendsto (smallGapEta S δ) atTop (nhds (⨆ n : ℕ, smallGapEta S δ n)) :=
  tendsto_atTop_ciSup (monotone_smallGapEta S δ)
    ⟨1, Set.forall_mem_range.mpr (smallGapEta_le_one S δ)⟩

/-- In any infinite group with `IsFiniteSymmGenSet S` and $\delta > 0$, the guard value $1$ already
belongs to the admissible overlap-ratio set (witnessed by $g_1 = g_2 = 1$ and $n_1 = n_2 = n$), so
`smallGapEta S δ n` equals the unguarded infimum over nonempty admissible quadruples. -/
theorem smallGapEta_eq_sInf_of_infinite [Infinite G] {S : Set G} (hS : IsFiniteSymmGenSet S)
    {δ : ℝ} (hδ : 0 < δ) (n : ℕ) :
    smallGapEta S δ n =
      sInf {r : ℝ | ∃ g₁ : G, ∃ n₁ : ℕ, ∃ g₂ : G, ∃ n₂ : ℕ,
        n < cayleyGrowth S n₁ ∧ cayleyBallGapRatio S (cayleyBallAt S g₂ n₂) g₁ n₁ < δ ∧
          r = cayleyBallOverlapRatio S g₁ n₁ g₂ n₂} := by
  set E := {r : ℝ | ∃ g₁ : G, ∃ n₁ : ℕ, ∃ g₂ : G, ∃ n₂ : ℕ,
    n < cayleyGrowth S n₁ ∧ cayleyBallGapRatio S (cayleyBallAt S g₂ n₂) g₁ n₁ < δ ∧
      r = cayleyBallOverlapRatio S g₁ n₁ g₂ n₂}
  have h1_mem : (1 : ℝ) ∈ E := by
    refine ⟨1, n, 1, n, ?_, ?_, (cayleyBallOverlapRatio_self hS 1 n).symm⟩
    · have hgrow := add_one_le_cayleyGrowth_of_infinite hS n
      omega
    · rw [(cayleyBallGapRatio_eq_zero_iff hS).mpr Subset.rfl]
      exact hδ
  rw [smallGapEta_def, Set.union_eq_right.mpr (Set.singleton_subset_iff.mpr h1_mem)]

/-- Sharpness of $\delta \le 1$: in any infinite group with `IsFiniteSymmGenSet S`, if $\delta > 1$
then every Cayley ball pair satisfies the gap condition, including disjoint balls, forcing
`smallGapEta S δ n = 0` for every $n \in \mathbb{N}$. -/
theorem smallGapEta_eq_zero_of_one_lt [Infinite G] {S : Set G} (hS : IsFiniteSymmGenSet S)
    {δ : ℝ} (hδ : 1 < δ) (n : ℕ) : smallGapEta S δ n = 0 := by
  refine le_antisymm ?_ (smallGapEta_nonneg S δ n)
  obtain ⟨g₂, hg₂⟩ := cayleySphere_nonempty_of_infinite hS 1 (n + 1)
  rw [mem_cayleySphere_iff] at hg₂
  have hdisj : Disjoint (cayleyBallAt S 1 n) (cayleyBallAt S g₂ 0) := by
    rw [cayleyBallAt_zero hS g₂, Set.disjoint_singleton_right, mem_cayleyBallAt_iff, hg₂]
    omega
  have h0_mem : (0 : ℝ) ∈ ({1} ∪ {r : ℝ | ∃ g₁ : G, ∃ n₁ : ℕ, ∃ g₂' : G, ∃ n₂ : ℕ,
      n < cayleyGrowth S n₁ ∧ cayleyBallGapRatio S (cayleyBallAt S g₂' n₂) g₁ n₁ < δ ∧
        r = cayleyBallOverlapRatio S g₁ n₁ g₂' n₂}) := by
    refine Set.mem_union_right _ ⟨1, n, g₂, 0, ?_, ?_,
      ((cayleyBallOverlapRatio_eq_zero_iff hS).mpr hdisj).symm⟩
    · have hgrow := add_one_le_cayleyGrowth_of_infinite hS n
      omega
    · exact (cayleyBallGapRatio_le_one hS _ 1 n).trans_lt hδ
  exact csInf_le (bddBelow_smallGapEta_union S δ n) h0_mem

/-- A subset $S \subseteq G$ satisfies the **small gap property** if for every $r \in (0, 1)$ there
exist $\delta > 0$ and $L > r$ such that $\lim_{n \to \infty} \eta_{G, S}(\delta, n) = L$. -/
def HasSmallGapProperty (S : Set G) : Prop :=
  ∀ r : ℝ, 0 < r → r < 1 →
    ∃ δ : ℝ, 0 < δ ∧ ∃ L : ℝ, r < L ∧ Tendsto (smallGapEta S δ) atTop (nhds L)

/-- Unfolding identity for `Group.HasSmallGapProperty`. -/
theorem hasSmallGapProperty_def (S : Set G) :
    HasSmallGapProperty S =
      (∀ r : ℝ, 0 < r → r < 1 →
        ∃ δ : ℝ, 0 < δ ∧ ∃ L : ℝ, r < L ∧ Tendsto (smallGapEta S δ) atTop (nhds L)) := by rfl

/-- Unfolding equivalence for `Group.HasSmallGapProperty`. -/
@[simp, grind =]
theorem hasSmallGapProperty_iff {S : Set G} :
    HasSmallGapProperty S ↔
      ∀ r : ℝ, 0 < r → r < 1 →
        ∃ δ : ℝ, 0 < δ ∧ ∃ L : ℝ, r < L ∧ Tendsto (smallGapEta S δ) atTop (nhds L) := by rfl

/-- Quantitative threshold characterization of `Group.HasSmallGapProperty` via monotonicity of
`Group.smallGapEta`. -/
theorem hasSmallGapProperty_iff_exists_nat {S : Set G} :
    HasSmallGapProperty S ↔
      ∀ r : ℝ, 0 < r → r < 1 →
        ∃ δ : ℝ, 0 < δ ∧ ∃ r' : ℝ, r < r' ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, r' ≤ smallGapEta S δ n := by
  rw [hasSmallGapProperty_iff]
  refine forall_congr' fun r ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ ?_
  constructor
  · rintro ⟨δ, hδ, L, hrL, hlim⟩
    refine ⟨δ, hδ, (r + L) / 2, by linarith, ?_⟩
    have hev := hlim.eventually (Ici_mem_nhds (show (r + L) / 2 < L by linarith))
    rcases Filter.eventually_atTop.mp hev with ⟨n₀, hn₀⟩
    exact ⟨n₀, hn₀⟩
  · rintro ⟨δ, hδ, r', hrr', n₀, hn₀⟩
    refine ⟨δ, hδ, ⨆ n : ℕ, smallGapEta S δ n, ?_, tendsto_smallGapEta_atTop S δ⟩
    have hle : smallGapEta S δ n₀ ≤ ⨆ n : ℕ, smallGapEta S δ n :=
      le_ciSup ⟨1, Set.forall_mem_range.mpr (smallGapEta_le_one S δ)⟩ n₀
    linarith [hn₀ n₀ le_rfl]

private lemma int_interval_gap_le_of_cayleyBallGapRatio_lt {g₁ g₂ : Multiplicative ℤ}
    {n₁ n₂ : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (hgap : cayleyBallGapRatio intSymmGenSet (cayleyBallAt intSymmGenSet g₂ n₂) g₁ n₁ < δ)
    (c d : ℤ)
    (hsub_Icc : ∀ z ∈ Set.Icc c d,
      z ∈ Set.Icc (Multiplicative.toAdd g₁ - (n₁ : ℤ)) (Multiplicative.toAdd g₁ + (n₁ : ℤ)))
    (hdisj_Icc : ∀ z ∈ Set.Icc c d,
      z ∉ Set.Icc (Multiplicative.toAdd g₂ - (n₂ : ℤ)) (Multiplicative.toAdd g₂ + (n₂ : ℤ))) :
    ((d - c + 1 : ℤ) : ℝ) ≤ δ * (cayleyGrowth intSymmGenSet n₁ : ℝ) + 1 := by
  have hS := isFiniteSymmGenSet_intSymmGenSet
  have hN_pos : (0 : ℝ) < (cayleyGrowth intSymmGenSet n₁ : ℝ) := by
    exact_mod_cast one_le_cayleyGrowth hS.finite hS.one_mem n₁
  by_cases hcd : c ≤ d
  · set m : ℕ := ((d - c) / 2).toNat
    have hm_int : (m : ℤ) = (d - c) / 2 := Int.toNat_of_nonneg (by omega)
    let x : Multiplicative ℤ := Multiplicative.ofAdd (c + (m : ℤ))
    have hx_sub : ∀ y ∈ cayleyBallAt intSymmGenSet x m, Multiplicative.toAdd y ∈ Set.Icc c d := by
      intro y hy
      rw [mem_cayleyBallAt_intSymmGenSet_iff, toAdd_ofAdd, Set.mem_Icc] at hy
      rw [Set.mem_Icc]
      omega
    have hmem : (cayleyGrowth intSymmGenSet m : ℝ) / (cayleyGrowth intSymmGenSet n₁ : ℝ) ∈
        ({0} ∪ {r : ℝ | ∃ y : Multiplicative ℤ, ∃ k : ℕ,
          cayleyBallAt intSymmGenSet y k ⊆ cayleyBallAt intSymmGenSet g₁ n₁ ∧
            Disjoint (cayleyBallAt intSymmGenSet y k) (cayleyBallAt intSymmGenSet g₂ n₂) ∧
            r = (cayleyGrowth intSymmGenSet k : ℝ) / (cayleyGrowth intSymmGenSet n₁ : ℝ)}) := by
      refine Set.mem_union_right _ ⟨x, m, ?_, ?_, rfl⟩
      · intro y hy
        exact mem_cayleyBallAt_intSymmGenSet_iff.mpr (hsub_Icc _ (hx_sub y hy))
      · rw [Set.disjoint_left]
        intro y hy hy2
        exact hdisj_Icc _ (hx_sub y hy) (mem_cayleyBallAt_intSymmGenSet_iff.mp hy2)
    have hratio_le : (cayleyGrowth intSymmGenSet m : ℝ) / (cayleyGrowth intSymmGenSet n₁ : ℝ) ≤
        cayleyBallGapRatio intSymmGenSet (cayleyBallAt intSymmGenSet g₂ n₂) g₁ n₁ :=
      le_csSup (bddAbove_cayleyBallGapRatio_union hS _ g₁ n₁) hmem
    have hlt : (cayleyGrowth intSymmGenSet m : ℝ) <
        δ * (cayleyGrowth intSymmGenSet n₁ : ℝ) :=
      (div_lt_iff₀ hN_pos).mp (hratio_le.trans_lt hgap)
    rw [cayleyGrowth_intSymmGenSet m] at hlt
    have hlen_int : d - c ≤ 2 * (m : ℤ) + 1 := by omega
    have hlen_real : ((d - c : ℤ) : ℝ) ≤ (2 * m + 1 : ℕ) := by exact_mod_cast hlen_int
    push_cast at hlt hlen_real ⊢
    linarith
  · have hneg : d - c + 1 ≤ 0 := by omega
    have hneg_real : ((d - c + 1 : ℤ) : ℝ) ≤ 0 := by exact_mod_cast hneg
    have hpos_prod : 0 < δ * (cayleyGrowth intSymmGenSet n₁ : ℝ) := mul_pos hδ hN_pos
    linarith

/-- `Group.intSymmGenSet` on `Multiplicative ℤ` satisfies `Group.HasSmallGapProperty`. -/
theorem hasSmallGapProperty_intSymmGenSet : HasSmallGapProperty intSymmGenSet := by
  have hS := isFiniteSymmGenSet_intSymmGenSet
  rw [hasSmallGapProperty_iff_exists_nat]
  intro r hr0 hr1
  have hδ : 0 < (1 - r) / 8 := by linarith
  let n₀ : ℕ := ⌈12 / (1 - r)⌉₊
  refine ⟨(1 - r) / 8, hδ, (1 + r) / 2, by linarith, n₀, fun n hn ↦ ?_⟩
  rw [smallGapEta_def]
  refine le_csInf ⟨1, Set.mem_union_left _ (Set.mem_singleton 1)⟩ ?_
  rintro y (hy1 | ⟨g₁, n₁, g₂, n₂, hgrow_gt, hgap, rfl⟩)
  · rw [Set.mem_singleton_iff] at hy1
    linarith
  · let a₁ : ℤ := Multiplicative.toAdd g₁
    let a₂ : ℤ := Multiplicative.toAdd g₂
    let u : ℤ := max (a₁ - (n₁ : ℤ)) (a₂ - (n₂ : ℤ))
    let v : ℤ := min (a₁ + (n₁ : ℤ)) (a₂ + (n₂ : ℤ))
    have huv : u ≤ v := by
      by_contra! hvu
      have hdisj : Disjoint (cayleyBallAt intSymmGenSet g₁ n₁)
          (cayleyBallAt intSymmGenSet g₂ n₂) := by
        rw [Set.disjoint_left]
        intro z hz1 hz2
        rw [mem_cayleyBallAt_intSymmGenSet_iff, Set.mem_Icc] at hz1 hz2
        have : u ≤ Multiplicative.toAdd z ∧ Multiplicative.toAdd z ≤ v :=
          ⟨max_le_iff.mpr ⟨hz1.1, hz2.1⟩, le_min_iff.mpr ⟨hz1.2, hz2.2⟩⟩
        omega
      have hpos : (0 : ℝ) < (cayleyGrowth intSymmGenSet n₁ : ℝ) := by
        exact_mod_cast one_le_cayleyGrowth hS.finite hS.one_mem n₁
      have h1_mem : (1 : ℝ) ∈ ({0} ∪ {q : ℝ | ∃ x : Multiplicative ℤ, ∃ m : ℕ,
          cayleyBallAt intSymmGenSet x m ⊆ cayleyBallAt intSymmGenSet g₁ n₁ ∧
            Disjoint (cayleyBallAt intSymmGenSet x m) (cayleyBallAt intSymmGenSet g₂ n₂) ∧
            q = (cayleyGrowth intSymmGenSet m : ℝ) / (cayleyGrowth intSymmGenSet n₁ : ℝ)}) :=
        Set.mem_union_right _ ⟨g₁, n₁, Subset.rfl, hdisj, (div_self hpos.ne').symm⟩
      have h1_le : 1 ≤ cayleyBallGapRatio intSymmGenSet
          (cayleyBallAt intSymmGenSet g₂ n₂) g₁ n₁ :=
        le_csSup (bddAbove_cayleyBallGapRatio_union hS _ g₁ n₁) h1_mem
      linarith
    have hL₁ := int_interval_gap_le_of_cayleyBallGapRatio_lt hδ hgap (a₁ - (n₁ : ℤ)) (u - 1)
      (fun z hz ↦ by
        rw [Set.mem_Icc] at hz ⊢
        have hv_le : v ≤ a₁ + (n₁ : ℤ) := min_le_left _ _
        omega)
      (fun z hz hz2 ↦ by
        rw [Set.mem_Icc] at hz hz2
        have hu_ge1 : a₁ - (n₁ : ℤ) ≤ u := le_max_left _ _
        have hu_eq : u = a₂ - (n₂ : ℤ) := by
          rcases max_choice (a₁ - (n₁ : ℤ)) (a₂ - (n₂ : ℤ)) with h | h <;> omega
        omega)
    have hL₂ := int_interval_gap_le_of_cayleyBallGapRatio_lt hδ hgap (v + 1) (a₁ + (n₁ : ℤ))
      (fun z hz ↦ by
        rw [Set.mem_Icc] at hz ⊢
        have hu_ge : a₁ - (n₁ : ℤ) ≤ u := le_max_left _ _
        omega)
      (fun z hz hz2 ↦ by
        rw [Set.mem_Icc] at hz hz2
        have hv_le1 : v ≤ a₁ + (n₁ : ℤ) := min_le_left _ _
        have hv_eq : v = a₂ + (n₂ : ℤ) := by
          rcases min_choice (a₁ + (n₁ : ℤ)) (a₂ + (n₂ : ℤ)) with h | h <;> omega
        omega)
    set m₀ : ℕ := ((v - u) / 2).toNat
    have hm₀_int : (m₀ : ℤ) = (v - u) / 2 := Int.toNat_of_nonneg (by omega)
    let x₀ : Multiplicative ℤ := Multiplicative.ofAdd (u + (m₀ : ℤ))
    have hx₀_sub : cayleyBallAt intSymmGenSet x₀ m₀ ⊆
        cayleyBallAt intSymmGenSet g₁ n₁ ∩ cayleyBallAt intSymmGenSet g₂ n₂ := by
      intro z hz
      rw [mem_cayleyBallAt_intSymmGenSet_iff, toAdd_ofAdd, Set.mem_Icc] at hz
      have hzu : u ≤ Multiplicative.toAdd z := by omega
      have hzv : Multiplicative.toAdd z ≤ v := by omega
      have hu1 : a₁ - (n₁ : ℤ) ≤ u := le_max_left _ _
      have hu2 : a₂ - (n₂ : ℤ) ≤ u := le_max_right _ _
      have hv1 : v ≤ a₁ + (n₁ : ℤ) := min_le_left _ _
      have hv2 : v ≤ a₂ + (n₂ : ℤ) := min_le_right _ _
      exact ⟨mem_cayleyBallAt_intSymmGenSet_iff.mpr ⟨by omega, by omega⟩,
        mem_cayleyBallAt_intSymmGenSet_iff.mpr ⟨by omega, by omega⟩⟩
    have hover_ge : (cayleyGrowth intSymmGenSet m₀ : ℝ) / (cayleyGrowth intSymmGenSet n₁ : ℝ) ≤
        cayleyBallOverlapRatio intSymmGenSet g₁ n₁ g₂ n₂ :=
      le_csSup (bddAbove_cayleyBallOverlapRatio_union hS g₁ n₁ g₂ n₂)
        (Set.mem_union_right _ ⟨x₀, m₀, hx₀_sub, rfl⟩)
    have hN₁_pos : 0 < (cayleyGrowth intSymmGenSet n₁ : ℝ) := by
      exact_mod_cast one_le_cayleyGrowth hS.finite hS.one_mem n₁
    have hN₁_gt_ceil : 12 / (1 - r) < (cayleyGrowth intSymmGenSet n₁ : ℝ) := by
      have hceil : 12 / (1 - r) ≤ (n₀ : ℝ) := Nat.le_ceil _
      have hn_lt : (n₀ : ℝ) < (cayleyGrowth intSymmGenSet n₁ : ℝ) := by
        exact_mod_cast lt_of_le_of_lt hn hgrow_gt
      exact lt_of_le_of_lt hceil hn_lt
    have hthree_div : 3 / (cayleyGrowth intSymmGenSet n₁ : ℝ) < (1 - r) / 4 := by
      have h1mr : 0 < 1 - r := by linarith
      have h12 : 12 < (cayleyGrowth intSymmGenSet n₁ : ℝ) * (1 - r) :=
        (div_lt_iff₀ h1mr).mp hN₁_gt_ceil
      rw [div_lt_div_iff₀ hN₁_pos (by positivity)]
      linarith
    have hint_id : (2 * (n₁ : ℤ) + 1) - 1 - ((u - 1) - (a₁ - (n₁ : ℤ)) + 1) -
        ((a₁ + (n₁ : ℤ)) - (v + 1) + 1) ≤ 2 * (m₀ : ℤ) + 1 := by omega
    have hreal_id : (cayleyGrowth intSymmGenSet n₁ : ℝ) - 1 -
        (((u - 1) - (a₁ - (n₁ : ℤ)) + 1 : ℤ) : ℝ) -
        (((a₁ + (n₁ : ℤ)) - (v + 1) + 1 : ℤ) : ℝ) ≤ (cayleyGrowth intSymmGenSet m₀ : ℝ) := by
      rw [cayleyGrowth_intSymmGenSet n₁, cayleyGrowth_intSymmGenSet m₀]
      have hcast : (((2 * (n₁ : ℤ) + 1) - 1 - ((u - 1) - (a₁ - (n₁ : ℤ)) + 1) -
          ((a₁ + (n₁ : ℤ)) - (v + 1) + 1) : ℤ) : ℝ) ≤ ((2 * (m₀ : ℤ) + 1 : ℤ) : ℝ) := by
        exact_mod_cast hint_id
      push_cast at hcast ⊢
      linarith
    have hm₀_lb : (1 - 2 * ((1 - r) / 8)) * (cayleyGrowth intSymmGenSet n₁ : ℝ) - 3 ≤
        (cayleyGrowth intSymmGenSet m₀ : ℝ) := by
      linarith
    have hdiv_lb : (1 - 2 * ((1 - r) / 8)) - 3 / (cayleyGrowth intSymmGenSet n₁ : ℝ) ≤
        (cayleyGrowth intSymmGenSet m₀ : ℝ) / (cayleyGrowth intSymmGenSet n₁ : ℝ) := by
      rw [le_div_iff₀ hN₁_pos]
      have halg : ((1 - 2 * ((1 - r) / 8)) - 3 / (cayleyGrowth intSymmGenSet n₁ : ℝ)) *
          (cayleyGrowth intSymmGenSet n₁ : ℝ) =
          (1 - 2 * ((1 - r) / 8)) * (cayleyGrowth intSymmGenSet n₁ : ℝ) - 3 := by
        field_simp [hN₁_pos.ne']
      linarith
    have hr'_le : (1 + r) / 2 ≤
        (1 - 2 * ((1 - r) / 8)) - 3 / (cayleyGrowth intSymmGenSet n₁ : ℝ) := by
      linarith
    exact hr'_le.trans (hdiv_lb.trans hover_ge)

/-- Sharpness of generation (`Subgroup.closure S = ⊤`): in the infinite virtually nilpotent group
`Multiplicative ℤ × Multiplicative (ZMod 2)`, the finite unital symmetric subset
`(·, 1) '' intSymmGenSet` generates an index-$2$ infinite cyclic subgroup rather than the full
group, and fails `Group.HasSmallGapProperty`. -/
theorem not_hasSmallGapProperty_prod_intSymmGenSet_one :
    ¬ HasSmallGapProperty
      ((fun x : Multiplicative ℤ ↦ (x, (1 : Multiplicative (ZMod 2)))) '' intSymmGenSet) := by
  let S : Set (Multiplicative ℤ × Multiplicative (ZMod 2)) :=
    (fun x : Multiplicative ℤ ↦ (x, (1 : Multiplicative (ZMod 2)))) '' intSymmGenSet
  let ι : Multiplicative ℤ →* Multiplicative ℤ × Multiplicative (ZMod 2) :=
    MonoidHom.inl (Multiplicative ℤ) (Multiplicative (ZMod 2))
  have hι_inj : Function.Injective ι := Prod.mk_left_injective 1
  have hS_eq : S = ι '' intSymmGenSet := rfl
  have hpow : ∀ k : ℕ, S ^ k = ι '' (intSymmGenSet ^ k) := fun k ↦ by
    induction k with
    | zero => simp; rfl
    | succ k ih =>
      rw [pow_succ, pow_succ, ih, hS_eq, ← Set.image_mul]
  have hgrow : ∀ k : ℕ, cayleyGrowth S k = 2 * k + 1 := fun k ↦ by
    rw [cayleyGrowth_def, hpow k, Set.ncard_image_of_injective _ hι_inj, ← cayleyGrowth_def,
      cayleyGrowth_intSymmGenSet]
  have hlen_snd_ne : ∀ z : Multiplicative ℤ × Multiplicative (ZMod 2),
      z.2 ≠ 1 → cayleyWordLength S z = 0 := fun z hz ↦ by
    have hempty : {k : ℕ | z ∈ cayleyBall S k} = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      rintro k hk
      change z ∈ cayleyBall S k at hk
      rw [cayleyBall_def, hpow k] at hk
      rcases hk with ⟨x, -, hx⟩
      exact hz (by simpa [ι] using (congrArg Prod.snd hx).symm)
    rw [cayleyWordLength_def, hempty, Nat.sInf_empty]
  have hlen_inl : ∀ x : Multiplicative ℤ,
      cayleyWordLength S (x, 1) = cayleyWordLength intSymmGenSet x := fun x ↦ by
    have hset : {k : ℕ | (x, (1 : Multiplicative (ZMod 2))) ∈ cayleyBall S k} =
        {k : ℕ | x ∈ cayleyBall intSymmGenSet k} := by
      ext k
      change (x, (1 : Multiplicative (ZMod 2))) ∈ cayleyBall S k ↔
        x ∈ cayleyBall intSymmGenSet k
      rw [cayleyBall_def, cayleyBall_def, hpow k]
      exact ⟨fun ⟨y, hy, hyx⟩ ↦ hι_inj hyx ▸ hy, fun hx ↦ ⟨x, hx, rfl⟩⟩
    rw [cayleyWordLength_def, cayleyWordLength_def, hset]
  let ε : Multiplicative (ZMod 2) := Multiplicative.ofAdd (1 : ZMod 2)
  have hε_ne : ε ≠ 1 := by
    intro h
    have h0 : (1 : ZMod 2) = 0 := by simpa [ε] using congrArg Multiplicative.toAdd h
    exact one_ne_zero h0
  have heta_zero : ∀ {δ : ℝ}, 0 < δ → ∀ n : ℕ, smallGapEta S δ n = 0 := by
    intro δ hδ n
    refine le_antisymm ?_ (smallGapEta_nonneg S δ n)
    let g₁ : Multiplicative ℤ × Multiplicative (ZMod 2) := (1, 1)
    let g₂ : Multiplicative ℤ × Multiplicative (ZMod 2) := (1, ε)
    have hB_mem : ∀ z : Multiplicative ℤ, (z, (1 : Multiplicative (ZMod 2))) ∈
        cayleyBallAt S g₂ 0 := fun z ↦ by
      rw [mem_cayleyBallAt_iff, Nat.le_zero, cayleyWordDist_def]
      refine hlen_snd_ne _ ?_
      change ε⁻¹ * 1 ≠ 1
      simpa using inv_ne_one.mpr hε_ne
    have hgap_zero : cayleyBallGapRatio S (cayleyBallAt S g₂ 0) g₁ n = 0 := by
      have hempty : {r : ℝ | ∃ x : Multiplicative ℤ × Multiplicative (ZMod 2), ∃ m : ℕ,
          cayleyBallAt S x m ⊆ cayleyBallAt S g₁ n ∧
            Disjoint (cayleyBallAt S x m) (cayleyBallAt S g₂ 0) ∧
            r = (cayleyGrowth S m : ℝ) / (cayleyGrowth S n : ℝ)} = ∅ := by
        rw [Set.eq_empty_iff_forall_notMem]
        rintro r ⟨⟨x₁, x₂⟩, m, -, hdisj, -⟩
        by_cases hx₂ : x₂ = 1
        · subst hx₂
          exact Set.disjoint_left.mp hdisj (self_mem_cayleyBallAt S (x₁, 1) m) (hB_mem x₁)
        · have hmem_xm : (x₁, (1 : Multiplicative (ZMod 2))) ∈ cayleyBallAt S (x₁, x₂) m := by
            rw [mem_cayleyBallAt_iff, cayleyWordDist_def,
              hlen_snd_ne _ (by simpa using inv_ne_one.mpr hx₂)]
            exact Nat.zero_le m
          exact Set.disjoint_left.mp hdisj hmem_xm (hB_mem x₁)
      rw [cayleyBallGapRatio_def, hempty, Set.union_empty, csSup_singleton]
    have hover_zero : cayleyBallOverlapRatio S g₁ n g₂ 0 = 0 := by
      have hempty : {r : ℝ | ∃ x : Multiplicative ℤ × Multiplicative (ZMod 2), ∃ m : ℕ,
          cayleyBallAt S x m ⊆ cayleyBallAt S g₁ n ∩ cayleyBallAt S g₂ 0 ∧
            r = (cayleyGrowth S m : ℝ) / (cayleyGrowth S n : ℝ)} = ∅ := by
        rw [Set.eq_empty_iff_forall_notMem]
        rintro r ⟨⟨x₁, x₂⟩, m, hsub, -⟩
        by_cases hx₂ : x₂ = 1
        · subst hx₂
          let w : Multiplicative ℤ × Multiplicative (ZMod 2) := (Multiplicative.ofAdd 1, ε)
          have hw_mem : w ∈ cayleyBallAt S (x₁, 1) m := by
            rw [mem_cayleyBallAt_iff, cayleyWordDist_def,
              hlen_snd_ne _ (by simpa [w] using hε_ne)]
            exact Nat.zero_le m
          have hw_in_g₂ : w ∈ cayleyBallAt S g₂ 0 := (hsub hw_mem).2
          rw [mem_cayleyBallAt_iff, cayleyWordDist_def] at hw_in_g₂
          have hprod : g₂⁻¹ * w = (Multiplicative.ofAdd 1, 1) := by
            ext <;> simp [g₂, w]
          rw [hprod, hlen_inl, cayleyWordLength_intSymmGenSet, toAdd_ofAdd] at hw_in_g₂
          omega
        · let w : Multiplicative ℤ × Multiplicative (ZMod 2) :=
            (Multiplicative.ofAdd ((n : ℤ) + 1), 1)
          have hw_mem : w ∈ cayleyBallAt S (x₁, x₂) m := by
            rw [mem_cayleyBallAt_iff, cayleyWordDist_def,
              hlen_snd_ne _ (by simpa [w] using inv_ne_one.mpr hx₂)]
            exact Nat.zero_le m
          have hw_in_g₁ : w ∈ cayleyBallAt S g₁ n := (hsub hw_mem).1
          rw [mem_cayleyBallAt_iff, cayleyWordDist_def] at hw_in_g₁
          have hprod : g₁⁻¹ * w = (Multiplicative.ofAdd ((n : ℤ) + 1), 1) := by
            ext <;> simp [g₁, w]
          rw [hprod, hlen_inl, cayleyWordLength_intSymmGenSet, toAdd_ofAdd] at hw_in_g₁
          omega
      rw [cayleyBallOverlapRatio_def, hempty, Set.union_empty, csSup_singleton]
    refine csInf_le (bddBelow_smallGapEta_union S δ n) (Set.mem_union_right _ ?_)
    refine ⟨g₁, n, g₂, 0, ?_, ?_, hover_zero.symm⟩
    · rw [hgrow n]; omega
    · rw [hgap_zero]; exact hδ
  intro hsg
  rw [hasSmallGapProperty_iff_exists_nat] at hsg
  obtain ⟨δ, hδ, r', hr', n₀, hn₀⟩ := hsg (1 / 2) (by norm_num) (by norm_num)
  have hle := hn₀ n₀ le_rfl
  rw [heta_zero hδ n₀] at hle
  linarith

end SmallGapProperty

/-! ### The Small Gap Conjecture -/

section SmallGapConjectureSection

/-- **The Small Gap Conjecture** (in universe `u`): every infinite virtually nilpotent group $G$
equipped with a finite unital symmetric generating set $S \subseteq G$ satisfying
`Group.HasSmallSphereProperty` also satisfies `Group.HasSmallGapProperty`. -/
def SmallGapConjecture.{u} : Prop :=
  ∀ (G : Type u) [Group G] [Infinite G] (S : Set G),
    IsFiniteSymmGenSet S → IsVirtuallyNilpotent G → HasSmallSphereProperty S →
      HasSmallGapProperty S

/-- Unfolding identity for `Group.SmallGapConjecture`. -/
theorem smallGapConjecture_def.{u} :
    SmallGapConjecture.{u} =
      (∀ (G : Type u) [Group G] [Infinite G] (S : Set G),
        IsFiniteSymmGenSet S → IsVirtuallyNilpotent G → HasSmallSphereProperty S →
          HasSmallGapProperty S) := by rfl

/-- Unfolding equivalence for `Group.SmallGapConjecture`. -/
@[simp, grind =]
theorem smallGapConjecture_iff.{u} :
    SmallGapConjecture.{u} ↔
      ∀ (G : Type u) [Group G] [Infinite G] (S : Set G),
        IsFiniteSymmGenSet S → IsVirtuallyNilpotent G → HasSmallSphereProperty S →
          HasSmallGapProperty S := by rfl

/-- Conditional specialization of `Group.SmallGapConjecture` to a fixed infinite virtually
nilpotent group $(G, S)$ satisfying `Group.HasSmallSphereProperty`. -/
theorem SmallGapConjecture.hasSmallGapProperty.{u} {G : Type u} [Group G] [Infinite G]
    {S : Set G} (hconj : SmallGapConjecture.{u}) (hS : IsFiniteSymmGenSet S)
    (hvn : IsVirtuallyNilpotent G) (hsph : HasSmallSphereProperty S) : HasSmallGapProperty S :=
  hconj G S hS hvn hsph

/-- Conditional quantitative threshold consequence of `Group.SmallGapConjecture` for any
$r \in (0, 1)$. -/
theorem SmallGapConjecture.exists_nat_smallGapEta.{u} {G : Type u} [Group G] [Infinite G]
    {S : Set G} (hconj : SmallGapConjecture.{u}) (hS : IsFiniteSymmGenSet S)
    (hvn : IsVirtuallyNilpotent G) (hsph : HasSmallSphereProperty S) {r : ℝ} (hr0 : 0 < r)
    (hr1 : r < 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ r' : ℝ, r < r' ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, r' ≤ smallGapEta S δ n :=
  hasSmallGapProperty_iff_exists_nat.mp (hconj.hasSmallGapProperty hS hvn hsph) r hr0 hr1

/-- Unconditional rank-$1$ joint non-vacuity and base-case verification of
`Group.SmallGapConjecture`: `(Multiplicative ℤ, intSymmGenSet)` jointly satisfies `Infinite`,
`IsFiniteSymmGenSet`, `IsVirtuallyNilpotent`, `HasSmallSphereProperty`, and
`HasSmallGapProperty`. -/
theorem smallGapConjecture_verified_intSymmGenSet :
    Infinite (Multiplicative ℤ) ∧
      IsFiniteSymmGenSet intSymmGenSet ∧
      IsVirtuallyNilpotent (Multiplicative ℤ) ∧
      HasSmallSphereProperty intSymmGenSet ∧
      HasSmallGapProperty intSymmGenSet :=
  ⟨inferInstance, isFiniteSymmGenSet_intSymmGenSet,
    (inferInstance : IsNilpotent (Multiplicative ℤ)).isVirtuallyNilpotent,
    hasSmallSphereProperty_intSymmGenSet, hasSmallGapProperty_intSymmGenSet⟩

end SmallGapConjectureSection

end Group
