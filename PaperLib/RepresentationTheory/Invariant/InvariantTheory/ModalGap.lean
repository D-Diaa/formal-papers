/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RepresentationTheory.InvariantTheory.FaceRotation
public import Mathlib.Algebra.Order.Archimedean.Defs
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs

import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Polynomial.Eval.Degree

/-!
# Polynomial Growth Bounds, Truncated Partial-Flag Dimension, and Levi Modal Gap

This module develops upper polynomial growth bounds `O(n ^ d)` on `ℕ`-valued sequences, their
uniform constant characterization and algebraic closure properties, asymptotic degree separation
against monomials and polynomials with positive leading coefficient over archimedean linearly
ordered fields, strict separation of exposed faces of pointed cones via polynomial growth bounds,
and combinatorial dimension and modal-gap identities associated with truncated partial flags and
two-block Levi centralizer parameters.

## Main definitions

* `PaperLib.Nat.HasPolyGrowth`: polynomial growth bound of degree at most `d` on `f : ℕ → ℕ`.
* `PaperLib.LieAlgebra.truncatedFlagDim`: truncated partial-flag dimension
  `δ_Fl(m, N) = m.choose 2 + m * (N - m)`.
* `PaperLib.LieAlgebra.twoBlockMaxDegree`: two-block stretched Littlewood–Richardson degree bound
  `d_max(r, s, a, b) : ℤ`.
* `PaperLib.LieAlgebra.leviAmbientDim`, `PaperLib.LieAlgebra.leviGroupDim`,
  `PaperLib.LieAlgebra.leviModalGap`: Levi fixed-component ambient dimension, Levi centralizer
  group dimension, and Levi centralizer modal gap `Δ_mode(r, s, a, b) : ℤ`.

## Main results

* `PaperLib.Nat.hasPolyGrowth_iff_forall`, `PaperLib.Nat.hasPolyGrowth_const`,
  `PaperLib.Nat.HasPolyGrowth.mono`, `PaperLib.Nat.HasPolyGrowth.of_le_degree`,
  `PaperLib.Nat.HasPolyGrowth.add`, `PaperLib.Nat.hasPolyGrowth_sum`,
  `PaperLib.Nat.HasPolyGrowth.mul`, `PaperLib.Nat.HasPolyGrowth.le_of_monomial_lower_bound`,
  `PaperLib.Nat.hasPolyGrowth_pow_iff`: uniform bound characterization, closure properties, and
  monomial degree separation for `PaperLib.Nat.HasPolyGrowth`.
* `PaperLib.Polynomial.natDegree_le_of_hasPolyGrowth_of_pos_leadingCoeff`,
  `PaperLib.Polynomial.degree_le_of_hasPolyGrowth_of_pos_leadingCoeff`: asymptotic polynomial degree
  dominance over archimedean linearly ordered fields.
* `PaperLib.PointedCone.notMem_exposedFace_of_hasPolyGrowth`,
  `PaperLib.PointedCone.exposedFace_lt_of_hasPolyGrowth`,
  `PaperLib.PointedCone.exposedFace_lt_of_hasPolyGrowth_monomial`: strict exposed-face separation on
  pointed cones from polynomial growth separation.
* `PaperLib.LieAlgebra.sum_range_sub_eq_truncatedFlagDim`,
  `PaperLib.LieAlgebra.twoBlockMaxDegree_eq`, `PaperLib.LieAlgebra.twoBlockMaxDegree_nonneg`,
  `PaperLib.LieAlgebra.sq_sum_le_choose_sum_add_two`,
  `PaperLib.LieAlgebra.choose_sum_add_two_sub_sq_sum_eq`: projective-bundle dimension sum and
  two-block `ℤ` and non-clamping `ℕ` degree factorizations.
* `PaperLib.LieAlgebra.leviAmbientDim_eq`, `PaperLib.LieAlgebra.leviModalGap_eq`,
  `PaperLib.LieAlgebra.one_le_leviModalGap`, `PaperLib.LieAlgebra.leviModalGap_pos`,
  `PaperLib.LieAlgebra.leviAmbientDim_add_three_sub_leviGroupDim_sub_eq`,
  `PaperLib.LieAlgebra.twoBlockMaxDegree_lt_of_leviAmbientDim_sub_le`: modal-gap cancellation
  `a * b * (r + s) - 1`, strict positivity, non-clamping `ℕ` subtraction guards, and strict modal
  dominance.

## References

* R. T. Rockafellar, *Convex Analysis* (1970), Princeton Mathematical Series 28, Sections 18--19,
  ISBN 0-691-08069-0.
* R. L. Graham, D. E. Knuth, and O. Patashnik, *Concrete Mathematics: A Foundation for Computer
  Science* (1994), Addison-Wesley, Chapter 9, ISBN 978-0-201-55802-9.
* W. Fulton, *Young Tableaux: With Applications to Representation Theory and Geometry* (1997),
  London Mathematical Society Student Texts 35, Sections 5.1 and 9.4, ISBN 978-0-521-56724-4.
* [W. Fulton and J. Harris, *Representation Theory: A First Course*][fulton2004] (2004), Graduate
  Texts in Mathematics 129, Lectures 14--15 and 23, doi:10.1007/978-1-4612-0979-9, ISBN
  0-387-97495-4, MR1153249.

## Tags

polynomial growth, exposed face, pointed cone, flag variety, Levi centralizer, modal gap
-/

public section

namespace PaperLib

namespace Nat

/-- A sequence `f : ℕ → ℕ` has polynomial growth of degree at most `d` if there exist constants
`C N : ℕ` such that `f n ≤ C * (n + 1) ^ d` for all `n ≥ N`. -/
def HasPolyGrowth (f : ℕ → ℕ) (d : ℕ) : Prop :=
  ∃ C N : ℕ, ∀ n ≥ N, f n ≤ C * (n + 1) ^ d

/-- Definitional unfolding of `PaperLib.Nat.HasPolyGrowth`. -/
theorem hasPolyGrowth_def (f : ℕ → ℕ) (d : ℕ) :
    HasPolyGrowth f d = ∃ C N : ℕ, ∀ n ≥ N, f n ≤ C * (n + 1) ^ d := by
  rfl

/-- Unfolding equivalence for `PaperLib.Nat.HasPolyGrowth`. -/
theorem hasPolyGrowth_iff {f : ℕ → ℕ} {d : ℕ} :
    HasPolyGrowth f d ↔ ∃ C N : ℕ, ∀ n ≥ N, f n ≤ C * (n + 1) ^ d := by
  rfl

/-- Uniform bound characterization of `PaperLib.Nat.HasPolyGrowth`: an eventually polynomial
sequence `f : ℕ → ℕ` of degree at most `d` admits a single global constant `C : ℕ` such that
`f n ≤ C * (n + 1) ^ d` for every `n : ℕ`, and conversely. -/
theorem hasPolyGrowth_iff_forall {f : ℕ → ℕ} {d : ℕ} :
    HasPolyGrowth f d ↔ ∃ C : ℕ, ∀ n : ℕ, f n ≤ C * (n + 1) ^ d := by
  refine ⟨fun ⟨C, N, hCN⟩ ↦ ?_, fun ⟨C, hC⟩ ↦ ⟨C, 0, fun n _ ↦ hC n⟩⟩
  refine ⟨C + ∑ k ∈ Finset.range N, f k, fun n ↦ ?_⟩
  have hpow : 1 ≤ (n + 1) ^ d := _root_.Nat.one_le_pow d (n + 1) (_root_.Nat.succ_pos n)
  rcases le_or_gt N n with hNn | hnN
  · exact (hCN n hNn).trans (_root_.Nat.mul_le_mul_right _ (_root_.Nat.le_add_right C _))
  · have hle_sum : f n ≤ ∑ k ∈ Finset.range N, f k :=
      Finset.single_le_sum (fun _ _ ↦ _root_.Nat.zero_le _) (Finset.mem_range.mpr hnN)
    calc f n
      _ ≤ C + ∑ k ∈ Finset.range N, f k := hle_sum.trans (_root_.Nat.le_add_left _ C)
      _ = (C + ∑ k ∈ Finset.range N, f k) * 1 := (_root_.Nat.mul_one _).symm
      _ ≤ (C + ∑ k ∈ Finset.range N, f k) * (n + 1) ^ d :=
        _root_.Nat.mul_le_mul_left _ hpow

/-- The identically zero sequence has polynomial growth of degree at most `d` for every `d : ℕ`. -/
theorem hasPolyGrowth_zero (d : ℕ) : HasPolyGrowth (fun _ ↦ 0) d :=
  ⟨0, 0, fun _ _ ↦ _root_.Nat.zero_le _⟩

/-- Every constant sequence `fun _ ↦ c` has polynomial growth of degree `0`. -/
theorem hasPolyGrowth_const (c : ℕ) : HasPolyGrowth (fun _ ↦ c) 0 :=
  ⟨c, 0, fun n _ ↦ by simp only [pow_zero, mul_one, le_rfl]⟩

/-- Joint monotonicity of `PaperLib.Nat.HasPolyGrowth`: if `f` has polynomial growth of degree at
most `d₁`, `g n ≤ f n` eventually, and `d₁ ≤ d₂`, then `g` has polynomial growth of degree at most
`d₂`. -/
theorem HasPolyGrowth.mono {f g : ℕ → ℕ} {d₁ d₂ : ℕ}
    (hf : HasPolyGrowth f d₁)
    (hgf : ∃ N₀ : ℕ, ∀ n ≥ N₀, g n ≤ f n)
    (hd : d₁ ≤ d₂) :
    HasPolyGrowth g d₂ := by
  obtain ⟨C, N₁, hCN₁⟩ := hf
  obtain ⟨N₀, hN₀⟩ := hgf
  refine ⟨C, max N₁ N₀, fun n hn ↦ ?_⟩
  calc g n
    _ ≤ f n := hN₀ n (le_trans (le_max_right N₁ N₀) hn)
    _ ≤ C * (n + 1) ^ d₁ := hCN₁ n (le_trans (le_max_left N₁ N₀) hn)
    _ ≤ C * (n + 1) ^ d₂ :=
      _root_.Nat.mul_le_mul_left C (_root_.Nat.pow_le_pow_right (_root_.Nat.succ_pos n) hd)

/-- Degree monotonicity of `PaperLib.Nat.HasPolyGrowth`: if `f` has polynomial growth of degree at
most `d₁` and `d₁ ≤ d₂`, then `f` has polynomial growth of degree at most `d₂`. -/
theorem HasPolyGrowth.of_le_degree {f : ℕ → ℕ} {d₁ d₂ : ℕ}
    (hf : HasPolyGrowth f d₁) (hd : d₁ ≤ d₂) :
    HasPolyGrowth f d₂ :=
  hf.mono ⟨0, fun _ _ ↦ le_rfl⟩ hd

/-- Eventual pointwise domination preserves `PaperLib.Nat.HasPolyGrowth` at fixed degree `d`. -/
theorem HasPolyGrowth.of_eventually_le {f g : ℕ → ℕ} {d : ℕ}
    (hf : HasPolyGrowth f d) (hgf : ∃ N₀ : ℕ, ∀ n ≥ N₀, g n ≤ f n) :
    HasPolyGrowth g d :=
  hf.mono hgf le_rfl

/-- Additive closure of `PaperLib.Nat.HasPolyGrowth` at degree `d`. -/
theorem HasPolyGrowth.add {f g : ℕ → ℕ} {d : ℕ}
    (hf : HasPolyGrowth f d) (hg : HasPolyGrowth g d) :
    HasPolyGrowth (fun n ↦ f n + g n) d := by
  obtain ⟨Cf, hCf⟩ := hasPolyGrowth_iff_forall.mp hf
  obtain ⟨Cg, hCg⟩ := hasPolyGrowth_iff_forall.mp hg
  refine hasPolyGrowth_iff_forall.mpr ⟨Cf + Cg, fun n ↦ ?_⟩
  simpa only [_root_.Nat.add_mul] using _root_.Nat.add_le_add (hCf n) (hCg n)

/-- Finite-sum closure of `PaperLib.Nat.HasPolyGrowth`: if every sequence `f i` (`i ∈ s`) has
polynomial growth of degree at most `d`, then `fun n ↦ ∑ i ∈ s, f i n` has polynomial growth of
degree at most `d`. -/
theorem hasPolyGrowth_sum {ι : Type*} {s : Finset ι} {f : ι → ℕ → ℕ} {d : ℕ}
    (hf : ∀ i ∈ s, HasPolyGrowth (f i) d) :
    HasPolyGrowth (fun n ↦ ∑ i ∈ s, f i n) d := by
  classical
  induction s using Finset.induction with
  | empty =>
    simpa only [Finset.sum_empty] using hasPolyGrowth_zero d
  | insert a s ha ih =>
    have ha_growth : HasPolyGrowth (f a) d := hf a (Finset.mem_insert_self a s)
    have hs_growth : HasPolyGrowth (fun n ↦ ∑ i ∈ s, f i n) d :=
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simpa only [Finset.sum_insert ha] using ha_growth.add hs_growth

/-- Multiplicative closure of `PaperLib.Nat.HasPolyGrowth`: if `f` has polynomial growth of degree
at most `d₁` and `g` has polynomial growth of degree at most `d₂`, then `fun n ↦ f n * g n` has
polynomial growth of degree at most `d₁ + d₂`. -/
theorem HasPolyGrowth.mul {f g : ℕ → ℕ} {d₁ d₂ : ℕ}
    (hf : HasPolyGrowth f d₁) (hg : HasPolyGrowth g d₂) :
    HasPolyGrowth (fun n ↦ f n * g n) (d₁ + d₂) := by
  obtain ⟨Cf, hCf⟩ := hasPolyGrowth_iff_forall.mp hf
  obtain ⟨Cg, hCg⟩ := hasPolyGrowth_iff_forall.mp hg
  refine hasPolyGrowth_iff_forall.mpr ⟨Cf * Cg, fun n ↦ ?_⟩
  calc f n * g n
    _ ≤ (Cf * (n + 1) ^ d₁) * (Cg * (n + 1) ^ d₂) := _root_.Nat.mul_le_mul (hCf n) (hCg n)
    _ = (Cf * Cg) * ((n + 1) ^ d₁ * (n + 1) ^ d₂) := by ring
    _ = (Cf * Cg) * (n + 1) ^ (d₁ + d₂) := by rw [← pow_add]

/-- Scaling a sequence of polynomial growth `≤ d` by a constant `c : ℕ` preserves polynomial
growth `≤ d`. -/
theorem HasPolyGrowth.const_mul {f : ℕ → ℕ} {d : ℕ} (c : ℕ) (hf : HasPolyGrowth f d) :
    HasPolyGrowth (fun n ↦ c * f n) d := by
  simpa only [_root_.Nat.zero_add] using (hasPolyGrowth_const c).mul hf

/-- The monomial sequence `fun n ↦ n ^ d` has polynomial growth of degree at most `d`. -/
theorem hasPolyGrowth_pow (d : ℕ) : HasPolyGrowth (fun n ↦ n ^ d) d :=
  hasPolyGrowth_iff_forall.mpr ⟨1, fun n ↦ by
    simpa only [one_mul] using _root_.Nat.pow_le_pow_left (_root_.Nat.le_succ n) d⟩

/-- Monomial lower-bound separation: if `f : ℕ → ℕ` has polynomial growth of degree at most `d`
and satisfies `c * n ^ m ≤ f n` for some `c ≥ 1` and all `n ≥ N₀`, then `m ≤ d`. -/
theorem HasPolyGrowth.le_of_monomial_lower_bound {f : ℕ → ℕ} {d m : ℕ}
    (hf : HasPolyGrowth f d)
    (hlow : ∃ c ≥ 1, ∃ N₀ : ℕ, ∀ n ≥ N₀, c * n ^ m ≤ f n) :
    m ≤ d := by
  obtain ⟨C, hC⟩ := hasPolyGrowth_iff_forall.mp hf
  obtain ⟨c, hc, N₀, hN₀⟩ := hlow
  by_contra hnot
  have hm : d + 1 ≤ m := _root_.Nat.gt_of_not_le hnot
  let n : ℕ := max N₀ (C * 2 ^ d + 1)
  have hn_N₀ : N₀ ≤ n := le_max_left N₀ _
  have hn_C : C * 2 ^ d + 1 ≤ n := le_max_right N₀ _
  have hn_pos : 1 ≤ n := le_trans (_root_.Nat.succ_pos _) hn_C
  have hn1 : n + 1 ≤ 2 * n := by omega
  -- Step 1: upper bound `f n` by `(C * 2 ^ d) * n ^ d` using `n + 1 ≤ 2 * n`.
  have hup : f n ≤ (C * 2 ^ d) * n ^ d := by
    calc f n
      _ ≤ C * (n + 1) ^ d := hC n
      _ ≤ C * (2 * n) ^ d :=
        _root_.Nat.mul_le_mul_left C (_root_.Nat.pow_le_pow_left hn1 d)
      _ = (C * 2 ^ d) * n ^ d := by rw [_root_.Nat.mul_pow, _root_.Nat.mul_assoc]
  -- Step 2: lower bound `f n` by `(C * 2 ^ d + 1) * n ^ d` via `c * n ^ m ≥ n ^ (d + 1)`.
  have hdn : (C * 2 ^ d + 1) * n ^ d ≤ f n := by
    calc (C * 2 ^ d + 1) * n ^ d
      _ ≤ n * n ^ d := _root_.Nat.mul_le_mul_right (n ^ d) hn_C
      _ = n ^ (d + 1) := (_root_.pow_succ' n d).symm
      _ ≤ n ^ m := _root_.Nat.pow_le_pow_right hn_pos hm
      _ = 1 * n ^ m := (_root_.Nat.one_mul _).symm
      _ ≤ c * n ^ m := _root_.Nat.mul_le_mul_right (n ^ m) hc
      _ ≤ f n := hN₀ n hn_N₀
  have hpow_pos : 0 < n ^ d := _root_.Nat.pow_pos hn_pos
  have hcontra : (C * 2 ^ d) * n ^ d + n ^ d ≤ (C * 2 ^ d) * n ^ d := by
    simpa only [_root_.Nat.succ_mul] using le_trans hdn hup
  omega

/-- Exact degree characterization for monomial sequences: `fun n ↦ n ^ m` has polynomial growth of
degree at most `d` if and only if `m ≤ d`. -/
theorem hasPolyGrowth_pow_iff {m d : ℕ} :
    HasPolyGrowth (fun n ↦ n ^ m) d ↔ m ≤ d :=
  ⟨fun hf ↦ hf.le_of_monomial_lower_bound
      ⟨1, le_rfl, 0, fun n _ ↦ by simp only [one_mul, le_rfl]⟩,
    fun h ↦ (hasPolyGrowth_pow m).of_le_degree h⟩

/-- For `d < m`, the monomial sequence `fun n ↦ n ^ m` does not have polynomial growth of degree at
most `d`. -/
theorem not_hasPolyGrowth_pow_of_lt {m d : ℕ} (h : d < m) :
    ¬ HasPolyGrowth (fun n ↦ n ^ m) d :=
  fun hf ↦ absurd (hasPolyGrowth_pow_iff.mp hf) (_root_.Nat.not_le_of_gt h)

/-- The quadratic sequence `fun n ↦ n ^ 2` has polynomial growth of degree at most `2`. -/
theorem hasPolyGrowth_sq_two : HasPolyGrowth (fun n ↦ n ^ 2) 2 :=
  hasPolyGrowth_pow 2

/-- The quadratic sequence `fun n ↦ n ^ 2` does not have polynomial growth of degree at most
`1`. -/
theorem not_hasPolyGrowth_sq_one : ¬ HasPolyGrowth (fun n ↦ n ^ 2) 1 :=
  not_hasPolyGrowth_pow_of_lt (by decide)

/-- There exists a sequence `f : ℕ → ℕ` with polynomial growth of degree at most `2` that does
not have polynomial growth of degree at most `1`. -/
theorem exists_hasPolyGrowth_two_not_one :
    ∃ f : ℕ → ℕ, Nontrivial ℕ ∧ HasPolyGrowth f 2 ∧ ¬ HasPolyGrowth f 1 :=
  ⟨fun n ↦ n ^ 2, inferInstance, hasPolyGrowth_sq_two, not_hasPolyGrowth_sq_one⟩

end Nat

namespace Polynomial

section ArchimedeanDegreeDominance

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

private lemma leadingCoeff_mul_sub_abs_sum_mul_pow_le_eval
    {P : _root_.Polynomial K} {k : ℕ} (hk : P.natDegree = k + 1)
    {x : K} (hx1 : (1 : K) ≤ x) :
    (P.leadingCoeff * x - ∑ i ∈ Finset.range (k + 1), |P.coeff i|) * x ^ k ≤ P.eval x := by
  let B : K := ∑ i ∈ Finset.range (k + 1), |P.coeff i|
  have hx0 : (0 : K) < x := lt_of_lt_of_le zero_lt_one hx1
  have hsum_low : -B * x ^ k ≤ ∑ i ∈ Finset.range (k + 1), P.coeff i * x ^ i := by
    have hrewrite : -B * x ^ k = ∑ i ∈ Finset.range (k + 1), -(|P.coeff i| * x ^ k) := by
      simp only [B, neg_mul, Finset.sum_mul, Finset.sum_neg_distrib]
    rw [hrewrite]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hik : i ≤ k := _root_.Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have h1 : |P.coeff i| * x ^ i ≤ |P.coeff i| * x ^ k :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx1 hik) (abs_nonneg _)
    have h2 : -(|P.coeff i| * x ^ i) ≤ P.coeff i * x ^ i := by
      simpa only [neg_mul] using
        mul_le_mul_of_nonneg_right (neg_abs_le (P.coeff i)) (pow_nonneg hx0.le i)
    linarith
  have heval_eq : P.eval x =
      (∑ i ∈ Finset.range (k + 1), P.coeff i * x ^ i) + P.leadingCoeff * x ^ (k + 1) := by
    rw [_root_.Polynomial.eval_eq_sum_range, hk, Finset.sum_range_succ, ← hk,
      _root_.Polynomial.coeff_natDegree]
  have hring : (P.leadingCoeff * x - B) * x ^ k = -B * x ^ k + P.leadingCoeff * x ^ (k + 1) := by
    ring
  linarith

variable [Archimedean K]

/-- Polynomial degree dominance over an archimedean linearly ordered field: if
`P : Polynomial K` has strictly positive leading coefficient, `f : ℕ → ℕ` has polynomial growth of
degree at most `d`, and `P.eval (n : K) ≤ (f n : K)` for all sufficiently large `n : ℕ`, then
`P.natDegree ≤ d`. -/
theorem natDegree_le_of_hasPolyGrowth_of_pos_leadingCoeff
    {P : _root_.Polynomial K} {f : ℕ → ℕ} {d : ℕ}
    (hP : 0 < P.leadingCoeff)
    (hf : Nat.HasPolyGrowth f d)
    (heval : ∃ N₀ : ℕ, ∀ n ≥ N₀, P.eval (n : K) ≤ (f n : K)) :
    P.natDegree ≤ d := by
  obtain ⟨C, hC⟩ := Nat.hasPolyGrowth_iff_forall.mp hf
  obtain ⟨N₀, hN₀⟩ := heval
  by_contra hlt
  obtain ⟨k, hk⟩ : ∃ k : ℕ, P.natDegree = k + 1 := ⟨P.natDegree - 1, by omega⟩
  have hdk : d ≤ k := by omega
  -- Step 1: choose `n : ℕ` large enough to exceed `N₀`, `1`, and `(B + C * 2^d) / P.leadingCoeff`.
  let B : K := ∑ i ∈ Finset.range (k + 1), |P.coeff i|
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt ((B + (C : K) * 2 ^ d) / P.leadingCoeff)
  let n : ℕ := max (max N₀ 1) N₁
  have hn_N₀ : N₀ ≤ n := le_trans (le_max_left N₀ 1) (le_max_left _ N₁)
  have hn_one : 1 ≤ n := le_trans (le_max_right N₀ 1) (le_max_left _ N₁)
  have hn_N₁ : N₁ ≤ n := le_max_right _ N₁
  let x : K := (n : K)
  have hx1 : (1 : K) ≤ x := _root_.Nat.one_le_cast.mpr hn_one
  have hx0 : (0 : K) < x := lt_of_lt_of_le zero_lt_one hx1
  -- Step 2: compare the polynomial lower bound against the upper growth bound at `x = (n : K)`.
  have hP_low : (P.leadingCoeff * x - B) * x ^ k ≤ P.eval x :=
    leadingCoeff_mul_sub_abs_sum_mul_pow_le_eval hk hx1
  have hf_le : (f n : K) ≤ ((C : K) * 2 ^ d) * x ^ k := by
    have hfnK : (f n : K) ≤ (C : K) * (x + 1) ^ d := by
      dsimp only [x]
      exact_mod_cast hC n
    have hpow1 : (x + 1) ^ d ≤ (2 * x) ^ d := pow_le_pow_left₀ (by linarith) (by linarith) d
    have hC2_nonneg : (0 : K) ≤ (C : K) * 2 ^ d :=
      mul_nonneg (_root_.Nat.cast_nonneg C) (pow_nonneg (by norm_num) d)
    calc (f n : K)
      _ ≤ (C : K) * (x + 1) ^ d := hfnK
      _ ≤ (C : K) * (2 * x) ^ d := mul_le_mul_of_nonneg_left hpow1 (_root_.Nat.cast_nonneg C)
      _ = ((C : K) * 2 ^ d) * x ^ d := by rw [mul_pow, mul_assoc]
      _ ≤ ((C : K) * 2 ^ d) * x ^ k :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx1 hdk) hC2_nonneg
  have hN₁_x : (B + (C : K) * 2 ^ d) / P.leadingCoeff < x :=
    lt_of_lt_of_le hN₁ (_root_.Nat.cast_le.mpr hn_N₁)
  have hcoeff_lt : (C : K) * 2 ^ d < P.leadingCoeff * x - B := by
    have h := (div_lt_iff₀ hP).mp hN₁_x
    linarith
  have hstrict : ((C : K) * 2 ^ d) * x ^ k < (P.leadingCoeff * x - B) * x ^ k :=
    mul_lt_mul_of_pos_right hcoeff_lt (pow_pos hx0 k)
  have hPn_le : P.eval x ≤ (f n : K) := hN₀ n hn_N₀
  linarith

/-- Extended-degree (`WithBot ℕ`) formulation of
`PaperLib.Polynomial.natDegree_le_of_hasPolyGrowth_of_pos_leadingCoeff`. -/
theorem degree_le_of_hasPolyGrowth_of_pos_leadingCoeff
    {P : _root_.Polynomial K} {f : ℕ → ℕ} {d : ℕ}
    (hP : 0 < P.leadingCoeff)
    (hf : Nat.HasPolyGrowth f d)
    (heval : ∃ N₀ : ℕ, ∀ n ≥ N₀, P.eval (n : K) ≤ (f n : K)) :
    P.degree ≤ (d : WithBot ℕ) :=
  _root_.Polynomial.degree_le_of_natDegree_le
    (natDegree_le_of_hasPolyGrowth_of_pos_leadingCoeff hP hf heval)

/-- Contrapositive of `PaperLib.Polynomial.natDegree_le_of_hasPolyGrowth_of_pos_leadingCoeff`:
a sequence `f : ℕ → ℕ` eventually dominating a polynomial `P` with positive leading coefficient
and `d < P.natDegree` cannot have polynomial growth of degree at most `d`. -/
theorem not_hasPolyGrowth_of_pos_leadingCoeff_of_lt_natDegree
    {P : _root_.Polynomial K} {f : ℕ → ℕ} {d : ℕ}
    (hP : 0 < P.leadingCoeff)
    (hdeg : d < P.natDegree)
    (heval : ∃ N₀ : ℕ, ∀ n ≥ N₀, P.eval (n : K) ≤ (f n : K)) :
    ¬ Nat.HasPolyGrowth f d := by
  intro hf
  have hle := natDegree_le_of_hasPolyGrowth_of_pos_leadingCoeff hP hf heval
  omega

end ArchimedeanDegreeDominance

end Polynomial

namespace PointedCone

section ExposedFacePolyGrowthSeparation

variable {𝕜 V K : Type*}
variable [Semiring 𝕜] [PartialOrder 𝕜] [IsOrderedRing 𝕜]
variable [AddCommMonoid V] [Module 𝕜 V]
variable [Field K] [LinearOrder K] [IsStrictOrderedRing K] [Archimedean K]

/-- If every point `x ∈ exposedFace C φ₀` carries a sequence `g x : ℕ → ℕ` of polynomial growth at
most `d`, while `g x₁` eventually dominates a polynomial `P : Polynomial K` with positive leading
coefficient and `d < P.natDegree`, then `x₁ ∉ exposedFace C φ₀`. -/
theorem notMem_exposedFace_of_hasPolyGrowth
    {C : _root_.PointedCone 𝕜 V} {φ₀ : V →ₗ[𝕜] 𝕜} {g : V → ℕ → ℕ} {d : ℕ} {x₁ : V}
    {P : _root_.Polynomial K}
    (hg₀ : ∀ x ∈ _root_.PointedCone.exposedFace C φ₀, Nat.HasPolyGrowth (g x) d)
    (hP_pos : 0 < P.leadingCoeff)
    (hP_deg : d < P.natDegree)
    (heval : ∃ N₀ : ℕ, ∀ n ≥ N₀, P.eval (n : K) ≤ (g x₁ n : K)) :
    x₁ ∉ _root_.PointedCone.exposedFace C φ₀ :=
  fun hx₁ ↦ Polynomial.not_hasPolyGrowth_of_pos_leadingCoeff_of_lt_natDegree
    hP_pos hP_deg heval (hg₀ x₁ hx₁)

/-- Strict separation of exposed faces via polynomial growth bounds: if
`exposedFace C φ₀ ≤ exposedFace C φ₁`, every `x ∈ exposedFace C φ₀` has `Nat.HasPolyGrowth (g x) d`,
and some `x₁ ∈ exposedFace C φ₁` eventually dominates a polynomial `P : Polynomial K` with
`0 < P.leadingCoeff` and `d < P.natDegree`, then `exposedFace C φ₀ < exposedFace C φ₁`. -/
theorem exposedFace_lt_of_hasPolyGrowth
    {C : _root_.PointedCone 𝕜 V} {φ₀ φ₁ : V →ₗ[𝕜] 𝕜} {g : V → ℕ → ℕ} {d : ℕ} {x₁ : V}
    {P : _root_.Polynomial K}
    (hle : _root_.PointedCone.exposedFace C φ₀ ≤ _root_.PointedCone.exposedFace C φ₁)
    (hg₀ : ∀ x ∈ _root_.PointedCone.exposedFace C φ₀, Nat.HasPolyGrowth (g x) d)
    (hx₁ : x₁ ∈ _root_.PointedCone.exposedFace C φ₁)
    (hP_pos : 0 < P.leadingCoeff)
    (hP_deg : d < P.natDegree)
    (heval : ∃ N₀ : ℕ, ∀ n ≥ N₀, P.eval (n : K) ≤ (g x₁ n : K)) :
    _root_.PointedCone.exposedFace C φ₀ < _root_.PointedCone.exposedFace C φ₁ := by
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have hx₀ : x₁ ∈ _root_.PointedCone.exposedFace C φ₀ := heq.symm ▸ hx₁
  exact notMem_exposedFace_of_hasPolyGrowth hg₀ hP_pos hP_deg heval hx₀

end ExposedFacePolyGrowthSeparation

section MonomialFaceSeparation

variable {𝕜 V : Type*}
variable [Semiring 𝕜] [PartialOrder 𝕜] [IsOrderedRing 𝕜]
variable [AddCommMonoid V] [Module 𝕜 V]

/-- Monomial lower-bound specialization of strict exposed-face separation over an ordered semiring
`𝕜`, requiring no auxiliary archimedean field `K`. -/
theorem exposedFace_lt_of_hasPolyGrowth_monomial
    {C : _root_.PointedCone 𝕜 V} {φ₀ φ₁ : V →ₗ[𝕜] 𝕜} {g : V → ℕ → ℕ} {d m : ℕ} {x₁ : V}
    (hle : _root_.PointedCone.exposedFace C φ₀ ≤ _root_.PointedCone.exposedFace C φ₁)
    (hg₀ : ∀ x ∈ _root_.PointedCone.exposedFace C φ₀, Nat.HasPolyGrowth (g x) d)
    (hx₁ : x₁ ∈ _root_.PointedCone.exposedFace C φ₁)
    (hdm : d < m)
    (hlow : ∃ c ≥ 1, ∃ N₀ : ℕ, ∀ n ≥ N₀, c * n ^ m ≤ g x₁ n) :
    _root_.PointedCone.exposedFace C φ₀ < _root_.PointedCone.exposedFace C φ₁ := by
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have hx₀ : x₁ ∈ _root_.PointedCone.exposedFace C φ₀ := heq.symm ▸ hx₁
  have hmd : m ≤ d := (hg₀ x₁ hx₀).le_of_monomial_lower_bound hlow
  omega

end MonomialFaceSeparation

end PointedCone

namespace LieAlgebra

section TruncatedFlagDim

/-- Truncated partial-flag dimension `δ_Fl(m, N) = Nat.choose m 2 + m * (N - m) ∈ ℕ`, representing
for `m ≤ N` the dimension of the partial flag variety `Fl(1, 2, ..., m; K ^ N)`. -/
@[expose] def truncatedFlagDim (m N : ℕ) : ℕ :=
  Nat.choose m 2 + m * (N - m)

/-- Definitional unfolding of `PaperLib.LieAlgebra.truncatedFlagDim`. -/
theorem truncatedFlagDim_def (m N : ℕ) :
    truncatedFlagDim m N = Nat.choose m 2 + m * (N - m) :=
  rfl

/-- At `m = 0`, `PaperLib.LieAlgebra.truncatedFlagDim 0 N` equals `0`. -/
@[simp, grind =]
theorem truncatedFlagDim_zero_left (N : ℕ) :
    truncatedFlagDim 0 N = 0 := by
  simp [truncatedFlagDim_def]

/-- At `m = N`, `PaperLib.LieAlgebra.truncatedFlagDim N N` equals `Nat.choose N 2`. -/
@[simp, grind =]
theorem truncatedFlagDim_self (N : ℕ) :
    truncatedFlagDim N N = Nat.choose N 2 := by
  simp [truncatedFlagDim_def]

/-- When `N ≤ m`, natural subtraction in `truncatedFlagDim m N` vanishes and
`truncatedFlagDim m N = Nat.choose m 2`. -/
theorem truncatedFlagDim_eq_choose_of_le {m N : ℕ} (h : N ≤ m) :
    truncatedFlagDim m N = Nat.choose m 2 := by
  rw [truncatedFlagDim_def, Nat.sub_eq_zero_of_le h, Nat.mul_zero, Nat.add_zero]

/-- Truncation-free shift formula for `truncatedFlagDim m (m + k)`. -/
theorem truncatedFlagDim_add (m k : ℕ) :
    truncatedFlagDim m (m + k) = Nat.choose m 2 + m * k := by
  rw [truncatedFlagDim_def, Nat.add_sub_cancel_left]

/-- Specialization of `PaperLib.LieAlgebra.truncatedFlagDim` to the two-block ambient flag
parameters `m = r + s` and `N = r + s + a * b`. -/
theorem truncatedFlagDim_add_mul (r s a b : ℕ) :
    truncatedFlagDim (r + s) (r + s + a * b) = Nat.choose (r + s) 2 + (r + s) * (a * b) :=
  truncatedFlagDim_add (r + s) (a * b)

/-- Iterative projective-bundle dimension sum: for every `m ≤ N`, the sum of fiber dimensions
`∑ k ∈ Finset.range m, (N - 1 - k)` equals `truncatedFlagDim m N`. -/
theorem sum_range_sub_eq_truncatedFlagDim {m N : ℕ} (hmN : m ≤ N) :
    ∑ k ∈ Finset.range m, (N - 1 - k) = truncatedFlagDim m N := by
  induction m with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, truncatedFlagDim_zero_left]
  | succ m ih =>
    rw [Finset.sum_range_succ, ih (Nat.le_of_succ_le hmN), truncatedFlagDim_def,
      truncatedFlagDim_def]
    have hchoose : Nat.choose (m + 1) 2 = m + Nat.choose m 2 := by
      simpa only [Nat.choose_one_right] using Nat.choose_succ_succ m 1
    have hsub1 : N - m = (N - (m + 1)) + 1 := by omega
    have hsub2 : N - 1 - m = N - (m + 1) := by omega
    rw [hchoose, hsub1, hsub2]
    ring

end TruncatedFlagDim

section TwoBlockAndLeviModalGap

private lemma two_mul_choose_two_int (n : ℕ) :
    2 * (Nat.choose n 2 : ℤ) = (n : ℤ) * ((n : ℤ) - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hchoose : Nat.choose (n + 1) 2 = n + Nat.choose n 2 := by
      simpa only [Nat.choose_one_right] using Nat.choose_succ_succ n 1
    push_cast [hchoose]
    linarith

/-- The two-block stretched Littlewood–Richardson degree bound `d_max(r, s, a, b) ∈ ℤ`. -/
@[expose] def twoBlockMaxDegree (r s a b : ℕ) : ℤ :=
  (Nat.choose r 2 : ℤ) + Nat.choose s 2 + Nat.choose (r + s) 2 +
    Nat.choose a 2 + Nat.choose b 2 + Nat.choose (a + b) 2 -
    (r : ℤ) ^ 2 - (s : ℤ) ^ 2 - (a : ℤ) ^ 2 - (b : ℤ) ^ 2 + 2

/-- Definitional unfolding of `PaperLib.LieAlgebra.twoBlockMaxDegree`. -/
theorem twoBlockMaxDegree_def (r s a b : ℕ) :
    twoBlockMaxDegree r s a b =
      (Nat.choose r 2 : ℤ) + Nat.choose s 2 + Nat.choose (r + s) 2 +
        Nat.choose a 2 + Nat.choose b 2 + Nat.choose (a + b) 2 -
        (r : ℤ) ^ 2 - (s : ℤ) ^ 2 - (a : ℤ) ^ 2 - (b : ℤ) ^ 2 + 2 :=
  rfl

/-- Exact factorization of `PaperLib.LieAlgebra.twoBlockMaxDegree` over `ℤ`:
`twoBlockMaxDegree r s a b = (r - 1) * (s - 1) + (a - 1) * (b - 1)`. -/
@[grind =]
theorem twoBlockMaxDegree_eq (r s a b : ℕ) :
    twoBlockMaxDegree r s a b = ((r : ℤ) - 1) * ((s : ℤ) - 1) + ((a : ℤ) - 1) * ((b : ℤ) - 1) := by
  have hr := two_mul_choose_two_int r
  have hs := two_mul_choose_two_int s
  have hrs := two_mul_choose_two_int (r + s)
  have ha := two_mul_choose_two_int a
  have hb := two_mul_choose_two_int b
  have hab := two_mul_choose_two_int (a + b)
  push_cast at hrs hab
  rw [twoBlockMaxDegree_def]
  linarith

/-- At `(1, 1, 1, 1)`, `PaperLib.LieAlgebra.twoBlockMaxDegree` vanishes. -/
@[simp]
theorem twoBlockMaxDegree_one_one_one_one :
    twoBlockMaxDegree 1 1 1 1 = 0 := by
  rw [twoBlockMaxDegree_eq]
  norm_num

/-- Whenever `1 ≤ r`, `1 ≤ s`, `1 ≤ a`, and `1 ≤ b`, `twoBlockMaxDegree r s a b` is nonnegative. -/
theorem twoBlockMaxDegree_nonneg {r s a b : ℕ}
    (hr : 1 ≤ r) (hs : 1 ≤ s) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    0 ≤ twoBlockMaxDegree r s a b := by
  rw [twoBlockMaxDegree_eq]
  exact add_nonneg
    (mul_nonneg (sub_nonneg.mpr (Nat.one_le_cast.mpr hr))
      (sub_nonneg.mpr (Nat.one_le_cast.mpr hs)))
    (mul_nonneg (sub_nonneg.mpr (Nat.one_le_cast.mpr ha))
      (sub_nonneg.mpr (Nat.one_le_cast.mpr hb)))

/-- Explicit non-clamping guard in `ℕ` for the two-block Littlewood–Richardson degree subtraction
whenever `1 ≤ r`, `1 ≤ s`, `1 ≤ a`, and `1 ≤ b`. -/
theorem sq_sum_le_choose_sum_add_two {r s a b : ℕ}
    (hr : 1 ≤ r) (hs : 1 ≤ s) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    r ^ 2 + s ^ 2 + a ^ 2 + b ^ 2 ≤
      Nat.choose r 2 + Nat.choose s 2 + Nat.choose (r + s) 2 +
        Nat.choose a 2 + Nat.choose b 2 + Nat.choose (a + b) 2 + 2 := by
  have hnonneg : 0 ≤ twoBlockMaxDegree r s a b := twoBlockMaxDegree_nonneg hr hs ha hb
  rw [twoBlockMaxDegree_def] at hnonneg
  have hcast : ((r ^ 2 + s ^ 2 + a ^ 2 + b ^ 2 : ℕ) : ℤ) ≤
      ((Nat.choose r 2 + Nat.choose s 2 + Nat.choose (r + s) 2 +
        Nat.choose a 2 + Nat.choose b 2 + Nat.choose (a + b) 2 + 2 : ℕ) : ℤ) := by
    push_cast
    linarith
  exact Nat.cast_le.mp hcast

/-- Exact truncation-free `ℕ` factorization of the two-block stretched Littlewood–Richardson
degree bound when `1 ≤ r`, `1 ≤ s`, `1 ≤ a`, and `1 ≤ b`. -/
theorem choose_sum_add_two_sub_sq_sum_eq {r s a b : ℕ}
    (hr : 1 ≤ r) (hs : 1 ≤ s) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (Nat.choose r 2 + Nat.choose s 2 + Nat.choose (r + s) 2 +
        Nat.choose a 2 + Nat.choose b 2 + Nat.choose (a + b) 2 + 2) -
      (r ^ 2 + s ^ 2 + a ^ 2 + b ^ 2) =
      (r - 1) * (s - 1) + (a - 1) * (b - 1) := by
  have hle := sq_sum_le_choose_sum_add_two hr hs ha hb
  have heq := twoBlockMaxDegree_eq r s a b
  rw [twoBlockMaxDegree_def] at heq
  apply Nat.cast_injective (R := ℤ)
  push_cast [Nat.cast_sub hle, Nat.cast_sub hr, Nat.cast_sub hs, Nat.cast_sub ha, Nat.cast_sub hb]
  linarith

/-- The Levi fixed-component ambient dimension `D_amb(r, s, a, b) ∈ ℕ`. -/
@[expose] def leviAmbientDim (r s a b : ℕ) : ℕ :=
  Nat.choose r 2 + Nat.choose a 2 + Nat.choose s 2 + Nat.choose b 2 +
    truncatedFlagDim (r + s) (r + s + a * b) + Nat.choose (a + b) 2

/-- Definitional unfolding of `PaperLib.LieAlgebra.leviAmbientDim`. -/
theorem leviAmbientDim_def (r s a b : ℕ) :
    leviAmbientDim r s a b =
      Nat.choose r 2 + Nat.choose a 2 + Nat.choose s 2 + Nat.choose b 2 +
        truncatedFlagDim (r + s) (r + s + a * b) + Nat.choose (a + b) 2 :=
  rfl

/-- At `(0, 0, 0, 0)`, `PaperLib.LieAlgebra.leviAmbientDim` equals `0`. -/
@[simp]
theorem leviAmbientDim_zero :
    leviAmbientDim 0 0 0 0 = 0 := by
  simp [leviAmbientDim_def]

/-- The Levi centralizer group dimension `D_grp(r, s, a, b) = r ^ 2 + a ^ 2 + s ^ 2 + b ^ 2 + 2`. -/
@[expose] def leviGroupDim (r s a b : ℕ) : ℕ :=
  r ^ 2 + a ^ 2 + s ^ 2 + b ^ 2 + 2

/-- Definitional unfolding of `PaperLib.LieAlgebra.leviGroupDim`. -/
theorem leviGroupDim_def (r s a b : ℕ) :
    leviGroupDim r s a b = r ^ 2 + a ^ 2 + s ^ 2 + b ^ 2 + 2 :=
  rfl

/-- At `(0, 0, 0, 0)`, `PaperLib.LieAlgebra.leviGroupDim` equals `2`. -/
@[simp, grind =]
theorem leviGroupDim_zero :
    leviGroupDim 0 0 0 0 = 2 := by
  simp [leviGroupDim_def]

/-- The Levi centralizer modal gap
`Δ_mode(r, s, a, b) = D_amb(r, s, a, b) - D_grp(r, s, a, b) + 3 - d_max(r, s, a, b) ∈ ℤ`. -/
@[expose] def leviModalGap (r s a b : ℕ) : ℤ :=
  (leviAmbientDim r s a b : ℤ) - leviGroupDim r s a b + 3 - twoBlockMaxDegree r s a b

/-- Definitional unfolding of `PaperLib.LieAlgebra.leviModalGap`. -/
theorem leviModalGap_def (r s a b : ℕ) :
    leviModalGap r s a b =
      (leviAmbientDim r s a b : ℤ) - leviGroupDim r s a b + 3 - twoBlockMaxDegree r s a b :=
  rfl

/-- Explicit binomial expansion of `PaperLib.LieAlgebra.leviAmbientDim`. -/
@[grind =]
theorem leviAmbientDim_eq (r s a b : ℕ) :
    leviAmbientDim r s a b =
      Nat.choose r 2 + Nat.choose a 2 + Nat.choose s 2 + Nat.choose b 2 +
        Nat.choose (r + s) 2 + (r + s) * (a * b) + Nat.choose (a + b) 2 := by
  rw [leviAmbientDim_def, truncatedFlagDim_add_mul]
  ring

/-- Cancellation identity for the Levi centralizer modal gap over `ℤ`: all six binomial
coefficients and all four squares cancel identically, leaving `a * b * (r + s) - 1`. -/
@[grind =]
theorem leviModalGap_eq (r s a b : ℕ) :
    leviModalGap r s a b = (a : ℤ) * b * (r + s) - 1 := by
  rw [leviModalGap_def, leviAmbientDim_eq, leviGroupDim_def, twoBlockMaxDegree_def]
  push_cast
  ring

/-- At `(0, 0, 0, 0)`, `PaperLib.LieAlgebra.leviModalGap` equals `-1`. -/
@[simp]
theorem leviModalGap_zero :
    leviModalGap 0 0 0 0 = -1 := by
  rw [leviModalGap_eq]
  norm_num

/-- At `(1, 1, 1, 1)`, `PaperLib.LieAlgebra.leviModalGap` equals `1`. -/
@[simp]
theorem leviModalGap_one_one_one_one :
    leviModalGap 1 1 1 1 = 1 := by
  rw [leviModalGap_eq]
  norm_num

/-- Sharp integer lower bound `1 ≤ leviModalGap r s a b` whenever `1 ≤ r`, `1 ≤ s`, `1 ≤ a`, and
`1 ≤ b`. -/
theorem one_le_leviModalGap {r s a b : ℕ}
    (hr : 1 ≤ r) (hs : 1 ≤ s) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    1 ≤ leviModalGap r s a b := by
  have hab : 1 ≤ a * b := Nat.mul_pos ha hb
  have hrs : 2 ≤ r + s := Nat.add_le_add hr hs
  have hprod : (2 : ℤ) ≤ (a : ℤ) * b * (r + s) := by
    exact_mod_cast (by simpa only [one_mul] using Nat.mul_le_mul hab hrs : 2 ≤ a * b * (r + s))
  rw [leviModalGap_eq]
  linarith

/-- Strict positivity `0 < leviModalGap r s a b` whenever `1 ≤ r`, `1 ≤ s`, `1 ≤ a`, and
`1 ≤ b`. -/
theorem leviModalGap_pos {r s a b : ℕ}
    (hr : 1 ≤ r) (hs : 1 ≤ s) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    0 < leviModalGap r s a b :=
  lt_of_lt_of_le zero_lt_one (one_le_leviModalGap hr hs ha hb)

/-- Non-clamping guard `leviGroupDim r s a b ≤ leviAmbientDim r s a b + 3` in `ℕ` whenever
`1 ≤ r`, `1 ≤ s`, `1 ≤ a`, and `1 ≤ b`. -/
theorem leviGroupDim_le_leviAmbientDim_add_three {r s a b : ℕ}
    (hr : 1 ≤ r) (hs : 1 ≤ s) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    leviGroupDim r s a b ≤ leviAmbientDim r s a b + 3 := by
  have hd : 0 ≤ twoBlockMaxDegree r s a b := twoBlockMaxDegree_nonneg hr hs ha hb
  have hgap : 1 ≤ leviModalGap r s a b := one_le_leviModalGap hr hs ha hb
  rw [leviModalGap_def] at hgap
  have hcast : (leviGroupDim r s a b : ℤ) ≤ ((leviAmbientDim r s a b + 3 : ℕ) : ℤ) := by
    push_cast
    linarith
  exact Nat.cast_le.mp hcast

/-- Non-clamping guard in `ℕ` showing that `(r - 1) * (s - 1) + (a - 1) * (b - 1)` is bounded by
`leviAmbientDim r s a b + 3 - leviGroupDim r s a b` whenever `1 ≤ r`, `1 ≤ s`, `1 ≤ a`, and
`1 ≤ b`. -/
theorem twoBlockFactor_le_leviAmbientDim_add_three_sub_leviGroupDim {r s a b : ℕ}
    (hr : 1 ≤ r) (hs : 1 ≤ s) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (r - 1) * (s - 1) + (a - 1) * (b - 1) ≤
      leviAmbientDim r s a b + 3 - leviGroupDim r s a b := by
  have hle_grp := leviGroupDim_le_leviAmbientDim_add_three hr hs ha hb
  have hgap : 1 ≤ leviModalGap r s a b := one_le_leviModalGap hr hs ha hb
  rw [leviModalGap_def, twoBlockMaxDegree_eq] at hgap
  have hcast : (((r - 1) * (s - 1) + (a - 1) * (b - 1) : ℕ) : ℤ) ≤
      ((leviAmbientDim r s a b + 3 - leviGroupDim r s a b : ℕ) : ℤ) := by
    push_cast [Nat.cast_sub hle_grp, Nat.cast_sub hr, Nat.cast_sub hs,
      Nat.cast_sub ha, Nat.cast_sub hb]
    linarith
  exact Nat.cast_le.mp hcast

/-- Exact truncation-free `ℕ` identity for the Levi centralizer modal gap whenever `1 ≤ r`,
`1 ≤ s`, `1 ≤ a`, and `1 ≤ b` (where `2 ≤ a * b * (r + s)`, so none of the `ℕ` subtractions
clamp). -/
theorem leviAmbientDim_add_three_sub_leviGroupDim_sub_eq {r s a b : ℕ}
    (hr : 1 ≤ r) (hs : 1 ≤ s) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (leviAmbientDim r s a b + 3 - leviGroupDim r s a b) -
        ((r - 1) * (s - 1) + (a - 1) * (b - 1)) =
      a * b * (r + s) - 1 := by
  have hle_grp := leviGroupDim_le_leviAmbientDim_add_three hr hs ha hb
  have hle_fac := twoBlockFactor_le_leviAmbientDim_add_three_sub_leviGroupDim hr hs ha hb
  have hpos_rhs : 1 ≤ a * b * (r + s) :=
    Nat.mul_pos (Nat.mul_pos ha hb) (le_trans hr (Nat.le_add_right r s))
  have heq := leviModalGap_eq r s a b
  rw [leviModalGap_def, twoBlockMaxDegree_eq] at heq
  apply Nat.cast_injective (R := ℤ)
  push_cast [Nat.cast_sub hle_fac, Nat.cast_sub hle_grp, Nat.cast_sub hpos_rhs,
    Nat.cast_sub hr, Nat.cast_sub hs, Nat.cast_sub ha, Nat.cast_sub hb]
  linarith

/-- Strict modal dominance: whenever `1 ≤ r`, `1 ≤ s`, `1 ≤ a`, and `1 ≤ b`, every integer
`M ≥ D_amb(r, s, a, b) - D_grp(r, s, a, b) + 3` strictly exceeds `twoBlockMaxDegree r s a b`. -/
theorem twoBlockMaxDegree_lt_of_leviAmbientDim_sub_le {r s a b : ℕ} {M : ℤ}
    (hr : 1 ≤ r) (hs : 1 ≤ s) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hM : (leviAmbientDim r s a b : ℤ) - leviGroupDim r s a b + 3 ≤ M) :
    twoBlockMaxDegree r s a b < M := by
  have hpos : 0 < leviModalGap r s a b := leviModalGap_pos hr hs ha hb
  rw [leviModalGap_def] at hpos
  linarith

/-- Boundary evaluations for `leviAmbientDim`, `leviGroupDim`, and `leviModalGap`: at
`(1, 1, 1, 1)`, `leviAmbientDim < leviGroupDim` (`4 < 6`) while `0 < leviModalGap 1 1 1 1`,
whereas `leviModalGap 1 0 1 1 = 0` and `leviModalGap 1 1 0 1 < 0`. -/
theorem exists_leviModalGap_pos_and_neg :
    Nontrivial ℤ ∧
      leviAmbientDim 1 1 1 1 < leviGroupDim 1 1 1 1 ∧
      0 < leviModalGap 1 1 1 1 ∧
      leviModalGap 1 0 1 1 = 0 ∧
      leviModalGap 1 1 0 1 < 0 := by
  refine ⟨inferInstance, ?_, leviModalGap_pos le_rfl le_rfl le_rfl le_rfl, ?_, ?_⟩
  · decide
  · rw [leviModalGap_eq]
    norm_num
  · rw [leviModalGap_eq]
    norm_num

end TwoBlockAndLeviModalGap

end LieAlgebra

end PaperLib
