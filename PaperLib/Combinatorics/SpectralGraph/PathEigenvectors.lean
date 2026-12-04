/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SpectralGraph.BridgeSpectrum
public import PaperLib.Combinatorics.SpectralGraph.MainEigenvalue

/-!
# Explicit Eigenvectors and Main-Eigenvalue Parity of Path Graphs

Explicit trigonometric adjacency eigenvectors `SimpleGraph.pathAdjEigenvec`, simplicity and
`1`-dimensional eigenspace spans, palindromic/skew-palindromic coordinate reversal symmetry, the
Lagrange sine summation identity `Real.sin_half_mul_sum_sin`, and the exact parity characterization
of the main eigenvalues of `SimpleGraph.pathGraph n` on top of
`PaperLib.Combinatorics.SpectralGraph.BridgeSpectrum` and
`PaperLib.Combinatorics.SpectralGraph.MainEigenvalue`.

## Main declarations

- **Lagrange sine summation**: `Real.sin_half_mul_sum_sin`.
- **Explicit path eigenvectors**: `SimpleGraph.pathAdjEigenvec`,
  `SimpleGraph.pathAdjEigenvec_def`, `SimpleGraph.pathAdjEigenvec_apply`,
  `SimpleGraph.pathAdjEigenvec_zero_pos`, `SimpleGraph.pathAdjEigenvec_ne_zero`,
  `SimpleGraph.pathAdjEigenvec_mem_eigenspace`.
- **Simplicity & 1D eigenspaces**: `SimpleGraph.eigenvalueMultiplicity_pathGraph_pathAdjEigenvalue`,
  `SimpleGraph.finrank_eigenspace_pathGraph_pathAdjEigenvalue`,
  `SimpleGraph.eigenspace_pathGraph_eq_span_pathAdjEigenvec`,
  `SimpleGraph.mem_eigenspace_pathGraph_iff_exists_smul`, `SimpleGraph.pathGraph_spectrum_iff`.
- **Palindromic / skew-palindromic symmetry**: `SimpleGraph.pathAdjEigenvec_rev`,
  `SimpleGraph.mem_eigenspace_pathGraph_rev`, `SimpleGraph.sum_eq_zero_of_skew_palindromic`.
- **Main-eigenvalue parity characterization**: `SimpleGraph.sin_half_mul_sum_pathAdjEigenvec`,
  `SimpleGraph.sin_lagrange_tail_ne_zero`, `SimpleGraph.sum_pathAdjEigenvec_eq_zero_iff`,
  `SimpleGraph.sum_eq_zero_of_mem_eigenspace_pathGraph_iff`,
  `SimpleGraph.exists_ne_zero_mem_eigenspace_pathGraph_sum_eq_zero_iff`,
  `SimpleGraph.isMainEigenvalue_pathAdjEigenvalue_iff`,
  `SimpleGraph.not_isMainEigenvalue_pathGraph_iff_exists_sum_eq_zero`,
  `SimpleGraph.mainEigenvalues_pathGraph_eq`, `SimpleGraph.ncard_mainEigenvalues_pathGraph`.
- **Concrete witnesses**: `SimpleGraph.isMainEigenvalue_pathAdjEigenvalue_three_zero`,
  `SimpleGraph.not_isMainEigenvalue_pathAdjEigenvalue_three_one`,
  `SimpleGraph.isMainEigenvalue_pathAdjEigenvalue_three_two`,
  `SimpleGraph.pi_lt_lagrange_angle_five_two`,
  `SimpleGraph.sin_lagrange_angle_five_two_ne_zero`,
  `SimpleGraph.sum_pathAdjEigenvec_five_two_ne_zero`,
  `SimpleGraph.isMainEigenvalue_pathAdjEigenvalue_five_two`.
-/

public section

open scoped Matrix

namespace Real

/-- **Lagrange sine summation identity**: for any `n : ℕ` and `θ : ℝ`,
`sin (θ / 2) * ∑ k ∈ range n, sin ((k + 1) * θ) = sin ((n + 1) * θ / 2) * sin (n * θ / 2)`. -/
theorem sin_half_mul_sum_sin (n : ℕ) (θ : ℝ) :
    Real.sin (θ / 2) * ∑ k ∈ Finset.range n, Real.sin (((k : ℝ) + 1) * θ) =
      Real.sin (((n : ℝ) + 1) * θ / 2) * Real.sin ((n : ℝ) * θ / 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have hprod : ∀ a b : ℝ,
        2 * (Real.sin a * Real.sin b) = Real.cos (a - b) - Real.cos (a + b) := fun a b ↦ by
      rw [Real.cos_sub, Real.cos_add]; ring
    apply mul_left_cancel₀ (show (2 : ℝ) ≠ 0 by norm_num)
    have h1 := hprod (θ / 2) (((n : ℝ) + 1) * θ)
    have h2 := hprod (((n : ℝ) + 1) * θ / 2) ((n : ℝ) * θ / 2)
    have h3 := hprod ((((n + 1 : ℕ) : ℝ) + 1) * θ / 2) (((n + 1 : ℕ) : ℝ) * θ / 2)
    have hcos_neg : Real.cos (θ / 2 - ((n : ℝ) + 1) * θ) =
        Real.cos (((n : ℝ) + 1) * θ / 2 + (n : ℝ) * θ / 2) := by
      rw [← Real.cos_neg]; congr 1; ring
    have ha : (((n + 1 : ℕ) : ℝ) + 1) * θ / 2 - ((n + 1 : ℕ) : ℝ) * θ / 2 =
        ((n : ℝ) + 1) * θ / 2 - (n : ℝ) * θ / 2 := by push_cast; ring
    have hb : θ / 2 + ((n : ℝ) + 1) * θ =
        (((n + 1 : ℕ) : ℝ) + 1) * θ / 2 + ((n + 1 : ℕ) : ℝ) * θ / 2 := by push_cast; ring
    rw [hcos_neg] at h1
    rw [ha, ← hb] at h3
    linarith

end Real

namespace SimpleGraph

/-! ### 1. Explicit Path Eigenvectors -/

section PathAdjEigenvec

/-- The `i`-th explicit sine eigenvector `k ↦ sin ((k + 1) * (i + 1) * π / (n + 1))` of the
`n`-vertex path graph `pathGraph n`. -/
noncomputable def pathAdjEigenvec (n : ℕ) (i k : Fin n) : ℝ :=
  Real.sin (((k.val : ℝ) + 1) * ((i.val : ℝ) + 1) * Real.pi / ((n : ℝ) + 1))

/-- Definitional expansion of `SimpleGraph.pathAdjEigenvec`. -/
theorem pathAdjEigenvec_def (n : ℕ) (i : Fin n) :
    pathAdjEigenvec n i = fun k : Fin n ↦
      Real.sin (((k.val : ℝ) + 1) * ((i.val : ℝ) + 1) * Real.pi / ((n : ℝ) + 1)) := by
  rfl

/-- Explicit sine evaluation formula for `SimpleGraph.pathAdjEigenvec n i k`. -/
@[simp, grind =]
theorem pathAdjEigenvec_apply (n : ℕ) (i k : Fin n) :
    pathAdjEigenvec n i k =
      Real.sin (((k.val : ℝ) + 1) * ((i.val : ℝ) + 1) * Real.pi / ((n : ℝ) + 1)) := by
  rfl

/-- The initial coordinate `k = 0` of `pathAdjEigenvec n i` is strictly positive. -/
theorem pathAdjEigenvec_zero_pos (n : ℕ) (i : Fin n) :
    0 < pathAdjEigenvec n i ⟨0, i.pos⟩ := by
  rw [pathAdjEigenvec_apply]
  simp only [Nat.cast_zero, zero_add, one_mul]
  have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  refine Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_
  rw [div_lt_iff₀ hn_pos]
  have hi_lt : (i.val : ℝ) + 1 < (n : ℝ) + 1 := by exact_mod_cast Nat.succ_lt_succ i.isLt
  nlinarith [Real.pi_pos]

/-- Every explicit path sine vector `pathAdjEigenvec n i` is nonzero. -/
theorem pathAdjEigenvec_ne_zero (n : ℕ) (i : Fin n) : pathAdjEigenvec n i ≠ 0 :=
  fun h ↦ (pathAdjEigenvec_zero_pos n i).ne' (congrFun h ⟨0, i.pos⟩)

private lemma sum_neighborFinset_pathGraph (n : ℕ) (f : Fin n → ℝ) (a : Fin n) :
    ∑ b ∈ (pathGraph n).neighborFinset a, f b =
      (if h0 : 0 < a.val then f ⟨a.val - 1, by omega⟩ else 0) +
        (if h1 : a.val + 1 < n then f ⟨a.val + 1, h1⟩ else 0) := by
  have hset : (pathGraph n).neighborFinset a =
      (if h0 : 0 < a.val then {⟨a.val - 1, by omega⟩} else ∅) ∪
        (if h1 : a.val + 1 < n then {⟨a.val + 1, h1⟩} else ∅) := by
    ext b
    have ha := a.isLt
    have hb := b.isLt
    simp only [mem_neighborFinset, pathGraph_adj, Finset.mem_union]
    split_ifs with h0 h1 <;> simp [Fin.ext_iff] <;> omega
  have hdisj : Disjoint (if h0 : 0 < a.val then ({⟨a.val - 1, by omega⟩} : Finset (Fin n)) else ∅)
      (if h1 : a.val + 1 < n then {⟨a.val + 1, h1⟩} else ∅) := by
    split_ifs <;> simp [Fin.ext_iff]
  rw [hset, Finset.sum_union hdisj]
  split_ifs <;> simp

/-- `pathAdjEigenvec n i` belongs to the real adjacency eigenspace of `pathGraph n` for
`pathAdjEigenvalue n i`. -/
theorem pathAdjEigenvec_mem_eigenspace (n : ℕ) (i : Fin n) :
    pathAdjEigenvec n i ∈ (pathGraph n).eigenspace (pathAdjEigenvalue n i) := by
  rw [mem_eigenspace_iff_sum_neighborFinset]
  intro a
  rw [sum_neighborFinset_pathGraph]
  let θ : ℝ := ((i.val : ℝ) + 1) * Real.pi / ((n : ℝ) + 1)
  have hleft :
      (if h0 : 0 < a.val then pathAdjEigenvec n i ⟨a.val - 1, by omega⟩ else 0) =
        Real.sin ((a.val : ℝ) * θ) := by
    split_ifs with h0
    · rw [pathAdjEigenvec_apply]
      have hcast : (((⟨a.val - 1, by omega⟩ : Fin n).val : ℝ) + 1) = (a.val : ℝ) := by
        exact_mod_cast Nat.sub_add_cancel h0
      rw [hcast]
      congr 1
      dsimp [θ]
      ring
    · have ha0 : a.val = 0 := by omega
      simp [ha0]
  have hright :
      (if h1 : a.val + 1 < n then pathAdjEigenvec n i ⟨a.val + 1, h1⟩ else 0) =
        Real.sin (((a.val : ℝ) + 2) * θ) := by
    split_ifs with h1
    · rw [pathAdjEigenvec_apply]
      have hcast : (((⟨a.val + 1, h1⟩ : Fin n).val : ℝ) + 1) = (a.val : ℝ) + 2 := by
        dsimp only; push_cast; ring
      rw [hcast]
      congr 1
      dsimp [θ]
      ring
    · have han : a.val + 1 = n := by have := a.isLt; omega
      have hne : (n : ℝ) + 1 ≠ 0 := by positivity
      have harg : ((a.val : ℝ) + 2) * θ = ((i.val + 1 : ℕ) : ℝ) * Real.pi := by
        have ha' : (a.val : ℝ) + 1 = (n : ℝ) := by exact_mod_cast han
        dsimp [θ]
        push_cast
        rw [show (a.val : ℝ) + 2 = (n : ℝ) + 1 by linarith]
        field_simp [hne]
      rw [harg, Real.sin_nat_mul_pi]
  rw [hleft, hright, pathAdjEigenvalue_apply, pathAdjEigenvec_apply]
  have hsub : (a.val : ℝ) * θ = ((a.val : ℝ) + 1) * θ - θ := by ring
  have hadd : ((a.val : ℝ) + 2) * θ = ((a.val : ℝ) + 1) * θ + θ := by ring
  rw [hsub, hadd, Real.sin_sub, Real.sin_add]
  rw [show ((a.val : ℝ) + 1) * θ =
      ((a.val : ℝ) + 1) * ((i.val : ℝ) + 1) * Real.pi / ((n : ℝ) + 1) by dsimp [θ]; ring]
  dsimp [θ]
  ring

end PathAdjEigenvec

/-! ### 2. Simplicity and One-Dimensional Eigenspaces -/

section PathGraphEigenspace

/-- Every trigonometric eigenvalue `pathAdjEigenvalue n i` of `pathGraph n` is simple. -/
theorem eigenvalueMultiplicity_pathGraph_pathAdjEigenvalue (n : ℕ) (i : Fin n) :
    (pathGraph n).eigenvalueMultiplicity (pathAdjEigenvalue n i) = 1 := by
  rw [eigenvalueMultiplicity_eq_card_filter_adjEigenvalues]
  let i₀ : Fin (Fintype.card (Fin n)) := Fin.cast (Fintype.card_fin n).symm i
  have hfilter :
      (Finset.univ.filter fun j : Fin (Fintype.card (Fin n)) ↦
          (pathGraph n).adjEigenvalues j = pathAdjEigenvalue n i) = {i₀} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    let j' : Fin n := Fin.cast (Fintype.card_fin n) j
    have hj : (pathGraph n).adjEigenvalues j = pathAdjEigenvalue n j' := by
      simpa [j'] using adjEigenvalues_pathGraph_eq_pathAdjEigenvalue n j'
    rw [hj, (pathAdjEigenvalue_strictAnti n).injective.eq_iff]
    exact ⟨fun h ↦ Fin.ext (by simpa [i₀, j'] using congrArg Fin.val h),
      fun h ↦ Fin.ext (by simpa [i₀, j'] using congrArg Fin.val h)⟩
  rw [hfilter, Finset.card_singleton]

/-- Every eigenspace `(pathGraph n).eigenspace (pathAdjEigenvalue n i)` has dimension `1`. -/
theorem finrank_eigenspace_pathGraph_pathAdjEigenvalue (n : ℕ) (i : Fin n) :
    Module.finrank ℝ ((pathGraph n).eigenspace (pathAdjEigenvalue n i)) = 1 := by
  rw [finrank_eigenspace_eq_eigenvalueMultiplicity,
    eigenvalueMultiplicity_pathGraph_pathAdjEigenvalue]

/-- Each eigenspace `(pathGraph n).eigenspace (pathAdjEigenvalue n i)` is the `1`-dimensional
real span of `pathAdjEigenvec n i`. -/
theorem eigenspace_pathGraph_eq_span_pathAdjEigenvec (n : ℕ) (i : Fin n) :
    (pathGraph n).eigenspace (pathAdjEigenvalue n i) =
      Submodule.span ℝ {pathAdjEigenvec n i} := by
  have hle : Submodule.span ℝ {pathAdjEigenvec n i} ≤
      (pathGraph n).eigenspace (pathAdjEigenvalue n i) :=
    Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (pathAdjEigenvec_mem_eigenspace n i))
  have hfin : Module.finrank ℝ (Submodule.span ℝ {pathAdjEigenvec n i}) =
      Module.finrank ℝ ((pathGraph n).eigenspace (pathAdjEigenvalue n i)) := by
    rw [finrank_span_singleton (pathAdjEigenvec_ne_zero n i),
      finrank_eigenspace_pathGraph_pathAdjEigenvalue]
  exact (Submodule.eq_of_le_of_finrank_eq hle hfin).symm

/-- Scalar-multiple characterization of the `pathAdjEigenvalue n i` eigenspace of `pathGraph n`.
-/
theorem mem_eigenspace_pathGraph_iff_exists_smul (n : ℕ) (i : Fin n) (v : Fin n → ℝ) :
    v ∈ (pathGraph n).eigenspace (pathAdjEigenvalue n i) ↔
      ∃ c : ℝ, v = c • pathAdjEigenvec n i := by
  rw [eigenspace_pathGraph_eq_span_pathAdjEigenvec, Submodule.mem_span_singleton]
  exact exists_congr fun _ ↦ eq_comm

/-- Complete spectral characterization of `pathGraph n`: `α` belongs to
`(pathGraph n).spectrumMultiset` if and only if `α = pathAdjEigenvalue n i` for some `i : Fin n`.
-/
theorem pathGraph_spectrum_iff (n : ℕ) (α : ℝ) :
    α ∈ (pathGraph n).spectrumMultiset ↔ ∃ i : Fin n, pathAdjEigenvalue n i = α := by
  rw [spectrumMultiset_eq_map_adjEigenvalues, Multiset.mem_map]
  constructor
  · rintro ⟨j, _, hj⟩
    refine ⟨Fin.cast (Fintype.card_fin n) j, ?_⟩
    simpa [← hj] using (adjEigenvalues_pathGraph_eq_pathAdjEigenvalue n
      (Fin.cast (Fintype.card_fin n) j)).symm
  · rintro ⟨i, hi⟩
    refine ⟨Fin.cast (Fintype.card_fin n).symm i, Finset.mem_val.mpr (Finset.mem_univ _), ?_⟩
    simpa [← hi] using adjEigenvalues_pathGraph_eq_pathAdjEigenvalue n i

end PathGraphEigenspace

/-! ### 3. Palindromic and Skew-Palindromic Reversal Symmetry -/

section PalindromicSymmetry

/-- Reversal symmetry of `pathAdjEigenvec`:
`pathAdjEigenvec n i k.rev = (-1) ^ i.val * pathAdjEigenvec n i k`. -/
theorem pathAdjEigenvec_rev (n : ℕ) (i k : Fin n) :
    pathAdjEigenvec n i k.rev = (-1 : ℝ) ^ i.val * pathAdjEigenvec n i k := by
  have hne : (n : ℝ) + 1 ≠ 0 := by positivity
  have hk : ((k.rev.val : ℝ) + 1) = ((n : ℝ) + 1) - ((k.val : ℝ) + 1) := by
    rw [Fin.val_rev, Nat.cast_sub k.isLt]
    push_cast
    ring
  have harg :
      ((k.rev.val : ℝ) + 1) * ((i.val : ℝ) + 1) * Real.pi / ((n : ℝ) + 1) =
        ((i.val + 1 : ℕ) : ℝ) * Real.pi -
          ((k.val : ℝ) + 1) * ((i.val : ℝ) + 1) * Real.pi / ((n : ℝ) + 1) := by
    rw [hk]
    push_cast
    field_simp [hne]
  rw [pathAdjEigenvec_apply, harg, Real.sin_nat_mul_pi_sub, pow_succ, mul_neg_one, neg_mul,
    neg_neg, pathAdjEigenvec_apply]

/-- Every eigenvector in `(pathGraph n).eigenspace (pathAdjEigenvalue n i)` satisfies the same
reversal symmetry `v k.rev = (-1) ^ i.val * v k`. -/
theorem mem_eigenspace_pathGraph_rev {n : ℕ} {i : Fin n} {v : Fin n → ℝ}
    (hv : v ∈ (pathGraph n).eigenspace (pathAdjEigenvalue n i)) (k : Fin n) :
    v k.rev = (-1 : ℝ) ^ i.val * v k := by
  obtain ⟨c, rfl⟩ := (mem_eigenspace_pathGraph_iff_exists_smul n i v).mp hv
  simp only [Pi.smul_apply, smul_eq_mul, pathAdjEigenvec_rev]
  ring

/-- Any skew-palindromic vector `v : Fin n → ℝ` (satisfying `v k.rev = -v k`) has coordinate sum
equal to `0`. -/
theorem sum_eq_zero_of_skew_palindromic {n : ℕ} {v : Fin n → ℝ}
    (h : ∀ k : Fin n, v k.rev = -v k) : ∑ k : Fin n, v k = 0 := by
  let e : Fin n ≃ Fin n := ⟨Fin.rev, Fin.rev, Fin.rev_rev, Fin.rev_rev⟩
  have hrev : ∑ k : Fin n, v k.rev = ∑ k : Fin n, v k := Equiv.sum_comp e v
  have hneg : ∑ k : Fin n, v k.rev = -(∑ k : Fin n, v k) := by
    simp_rw [h, Finset.sum_neg_distrib]
  linarith

end PalindromicSymmetry

/-! ### 4. Lagrange Sine Sum and Main-Eigenvalue Parity Characterization -/

section MainEigenvalues

/-- Specialization of Lagrange's sine summation identity to `pathAdjEigenvec n i`. -/
theorem sin_half_mul_sum_pathAdjEigenvec (n : ℕ) (i : Fin n) :
    Real.sin (((i.val : ℝ) + 1) * Real.pi / (2 * ((n : ℝ) + 1))) *
        (∑ k : Fin n, pathAdjEigenvec n i k) =
      Real.sin (((i.val : ℝ) + 1) * Real.pi / 2) *
        Real.sin ((n : ℝ) * ((i.val : ℝ) + 1) * Real.pi / (2 * ((n : ℝ) + 1))) := by
  let θ : ℝ := ((i.val : ℝ) + 1) * Real.pi / ((n : ℝ) + 1)
  have hne : (n : ℝ) + 1 ≠ 0 := by positivity
  have hsum : ∑ k : Fin n, pathAdjEigenvec n i k =
      ∑ k ∈ Finset.range n, Real.sin (((k : ℝ) + 1) * θ) := by
    rw [show (fun k : Fin n ↦ pathAdjEigenvec n i k) =
        fun k : Fin n ↦ Real.sin (((k.val : ℝ) + 1) * θ) from funext fun k ↦ by
      rw [pathAdjEigenvec_apply]; congr 1; dsimp [θ]; ring]
    exact Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ Real.sin (((k : ℝ) + 1) * θ)) n
  have h1 : θ / 2 = ((i.val : ℝ) + 1) * Real.pi / (2 * ((n : ℝ) + 1)) := by
    dsimp [θ]; field_simp [hne]
  have h2 : ((n : ℝ) + 1) * θ / 2 = ((i.val : ℝ) + 1) * Real.pi / 2 := by
    dsimp [θ]; field_simp [hne]
  have h3 : (n : ℝ) * θ / 2 =
      (n : ℝ) * ((i.val : ℝ) + 1) * Real.pi / (2 * ((n : ℝ) + 1)) := by
    dsimp [θ]; field_simp [hne]
  rw [hsum, ← h1, ← h2, ← h3]
  exact Real.sin_half_mul_sum_sin n θ

private lemma sin_half_angle_pos (n : ℕ) (i : Fin n) :
    0 < Real.sin (((i.val : ℝ) + 1) * Real.pi / (2 * ((n : ℝ) + 1))) := by
  have hn_pos : (0 : ℝ) < 2 * ((n : ℝ) + 1) := by positivity
  refine Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_
  rw [div_lt_iff₀ hn_pos]
  have hi_lt : (i.val : ℝ) + 1 < (n : ℝ) + 1 := by exact_mod_cast Nat.succ_lt_succ i.isLt
  nlinarith [Real.pi_pos]

/-- The tail sine factor `sin (n * (i + 1) * π / (2 * (n + 1)))` is nonzero for every `i : Fin n`,
established via `gcd (n + 1) n = 1` without assuming the angle lies in `(0, π)`. -/
theorem sin_lagrange_tail_ne_zero (n : ℕ) (i : Fin n) :
    Real.sin ((n : ℝ) * ((i.val : ℝ) + 1) * Real.pi / (2 * ((n : ℝ) + 1))) ≠ 0 := by
  intro hsin
  obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.mp hsin
  have hden : (2 * ((n : ℝ) + 1)) ≠ 0 := by positivity
  have hmul : (m : ℝ) * Real.pi * (2 * ((n : ℝ) + 1)) =
      (n : ℝ) * ((i.val : ℝ) + 1) * Real.pi := by
    rw [hm, div_mul_cancel₀ _ hden]
  have hreal : (n : ℝ) * ((i.val : ℝ) + 1) = 2 * ((n : ℝ) + 1) * (m : ℝ) :=
    mul_right_cancel₀ Real.pi_pos.ne' (by linarith)
  have hint : (n : ℤ) * ((i.val : ℤ) + 1) = 2 * ((n : ℤ) + 1) * m := by
    exact_mod_cast hreal
  have hdvd_int : ((n + 1 : ℕ) : ℤ) ∣ ((n * (i.val + 1) : ℕ) : ℤ) :=
    ⟨2 * m, by push_cast; linarith⟩
  have hdvd_nat : (n + 1) ∣ n * (i.val + 1) := Int.natCast_dvd_natCast.mp hdvd_int
  have hcop : Nat.Coprime (n + 1) n := Nat.coprime_self_add_left.mpr (Nat.coprime_one_left n)
  have hdvd_succ : (n + 1) ∣ (i.val + 1) := hcop.dvd_of_dvd_mul_left hdvd_nat
  have hle : n + 1 ≤ i.val + 1 := Nat.le_of_dvd (Nat.succ_pos _) hdvd_succ
  have hilt := i.isLt
  omega

private lemma sin_half_pi_mul_eq_zero_iff (k : ℕ) :
    Real.sin (((k : ℝ) + 1) * Real.pi / 2) = 0 ↔ Odd k := by
  constructor
  · intro hsin
    rw [← Nat.not_even_iff_odd]
    rintro ⟨q, hq⟩
    have hk : k = 2 * q := by omega
    rw [hk] at hsin
    have harg : (((2 * q : ℕ) : ℝ) + 1) * Real.pi / 2 =
        Real.pi / 2 + (q : ℕ) * Real.pi := by push_cast; ring
    rw [harg, Real.sin_add_nat_mul_pi, Real.sin_pi_div_two, mul_one] at hsin
    exact pow_ne_zero q (by norm_num) hsin
  · rintro ⟨q, rfl⟩
    have harg : (((2 * q + 1 : ℕ) : ℝ) + 1) * Real.pi / 2 = ((q + 1 : ℕ) : ℝ) * Real.pi := by
      push_cast; ring
    rw [harg, Real.sin_nat_mul_pi]

/-- The coordinate sum of `pathAdjEigenvec n i` vanishes if and only if `Odd i.val`. -/
theorem sum_pathAdjEigenvec_eq_zero_iff (n : ℕ) (i : Fin n) :
    (∑ k : Fin n, pathAdjEigenvec n i k = 0) ↔ Odd i.val := by
  have h1 : Real.sin (((i.val : ℝ) + 1) * Real.pi / (2 * ((n : ℝ) + 1))) ≠ 0 :=
    (sin_half_angle_pos n i).ne'
  have h2 : Real.sin ((n : ℝ) * ((i.val : ℝ) + 1) * Real.pi / (2 * ((n : ℝ) + 1))) ≠ 0 :=
    sin_lagrange_tail_ne_zero n i
  have hmul := sin_half_mul_sum_pathAdjEigenvec n i
  constructor
  · intro hsum
    rw [hsum, mul_zero] at hmul
    exact (sin_half_pi_mul_eq_zero_iff i.val).mp ((mul_eq_zero.mp hmul.symm).resolve_right h2)
  · intro hodd
    have hsin0 := (sin_half_pi_mul_eq_zero_iff i.val).mpr hodd
    rw [hsin0, zero_mul] at hmul
    exact (mul_eq_zero.mp hmul).resolve_left h1

/-- Every vector in `(pathGraph n).eigenspace (pathAdjEigenvalue n i)` has coordinate sum `0` if
and only if `Odd i.val`. -/
theorem sum_eq_zero_of_mem_eigenspace_pathGraph_iff (n : ℕ) (i : Fin n) :
    (∀ v ∈ (pathGraph n).eigenspace (pathAdjEigenvalue n i), ∑ k : Fin n, v k = 0) ↔
      Odd i.val := by
  constructor
  · intro h
    exact (sum_pathAdjEigenvec_eq_zero_iff n i).mp
      (h (pathAdjEigenvec n i) (pathAdjEigenvec_mem_eigenspace n i))
  · intro hodd v hv
    obtain ⟨c, rfl⟩ := (mem_eigenspace_pathGraph_iff_exists_smul n i v).mp hv
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum,
      (sum_pathAdjEigenvec_eq_zero_iff n i).mpr hodd, mul_zero]

/-- Existence of a nonzero eigenvector in `(pathGraph n).eigenspace (pathAdjEigenvalue n i)`
orthogonal to the all-ones vector is equivalent to `Odd i.val`. -/
theorem exists_ne_zero_mem_eigenspace_pathGraph_sum_eq_zero_iff (n : ℕ) (i : Fin n) :
    (∃ v ∈ (pathGraph n).eigenspace (pathAdjEigenvalue n i),
        v ≠ 0 ∧ ∑ k : Fin n, v k = 0) ↔ Odd i.val := by
  constructor
  · rintro ⟨v, hv, hne, hsum⟩
    obtain ⟨c, rfl⟩ := (mem_eigenspace_pathGraph_iff_exists_smul n i v).mp hv
    have hc : c ≠ 0 := fun h0 ↦ hne (by simp [h0])
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, mul_eq_zero] at hsum
    exact (sum_pathAdjEigenvec_eq_zero_iff n i).mp (hsum.resolve_left hc)
  · intro hodd
    exact ⟨pathAdjEigenvec n i, pathAdjEigenvec_mem_eigenspace n i,
      pathAdjEigenvec_ne_zero n i, (sum_pathAdjEigenvec_eq_zero_iff n i).mpr hodd⟩

/-- **Main-eigenvalue parity characterization**: `pathAdjEigenvalue n i` is a main eigenvalue of
`pathGraph n` if and only if `Even i.val`. -/
theorem isMainEigenvalue_pathAdjEigenvalue_iff (n : ℕ) (i : Fin n) :
    (pathGraph n).IsMainEigenvalue (pathAdjEigenvalue n i) ↔ Even i.val := by
  rw [isMainEigenvalue_iff]
  simp_rw [← mem_eigenspace_iff (pathGraph n) (pathAdjEigenvalue n i)]
  have hnot :
      (∃ v ∈ (pathGraph n).eigenspace (pathAdjEigenvalue n i), ∑ k : Fin n, v k ≠ 0) ↔
        ¬ ∀ v ∈ (pathGraph n).eigenspace (pathAdjEigenvalue n i), ∑ k : Fin n, v k = 0 := by
    push Not; rfl
  rw [hnot, sum_eq_zero_of_mem_eigenspace_pathGraph_iff, Nat.not_odd_iff_even]

/-- An eigenvalue `α ∈ (pathGraph n).spectrumMultiset` fails to be a main eigenvalue if and only
if it admits a nonzero eigenvector orthogonal to the all-ones vector. -/
theorem not_isMainEigenvalue_pathGraph_iff_exists_sum_eq_zero {n : ℕ} {α : ℝ}
    (hα : α ∈ (pathGraph n).spectrumMultiset) :
    ¬ (pathGraph n).IsMainEigenvalue α ↔
      ∃ v ∈ (pathGraph n).eigenspace α, v ≠ 0 ∧ ∑ k : Fin n, v k = 0 := by
  obtain ⟨i, rfl⟩ := (pathGraph_spectrum_iff n α).mp hα
  rw [isMainEigenvalue_pathAdjEigenvalue_iff, Nat.not_even_iff_odd,
    exists_ne_zero_mem_eigenspace_pathGraph_sum_eq_zero_iff]

/-- Exact characterization of `(pathGraph n).mainEigenvalues` as the even-indexed trigonometric
eigenvalues `pathAdjEigenvalue n i`. -/
theorem mainEigenvalues_pathGraph_eq (n : ℕ) :
    (pathGraph n).mainEigenvalues = {pathAdjEigenvalue n i | (i : Fin n) (_ : Even i.val)} := by
  ext α
  rw [mem_mainEigenvalues_iff]
  constructor
  · intro hα
    have hmem : α ∈ (pathGraph n).spectrumMultiset := by
      rw [mem_spectrumMultiset_iff_exists_eigenvector]
      obtain ⟨v, hv, hsum⟩ := (isMainEigenvalue_iff _ _).mp hα
      exact ⟨v, fun h0 ↦ hsum (by simp [h0]), (mem_eigenspace_iff _ _ _).mpr hv⟩
    obtain ⟨i, rfl⟩ := (pathGraph_spectrum_iff n α).mp hmem
    exact ⟨i, (isMainEigenvalue_pathAdjEigenvalue_iff n i).mp hα, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    exact (isMainEigenvalue_pathAdjEigenvalue_iff n i).mpr hi

/-- Exact main-eigenvalue count for the `n`-vertex path graph:
`(pathGraph n).mainEigenvalues.ncard = (n + 1) / 2`. -/
theorem ncard_mainEigenvalues_pathGraph (n : ℕ) :
    (pathGraph n).mainEigenvalues.ncard = (n + 1) / 2 := by
  have hset : (pathGraph n).mainEigenvalues =
      ((Finset.univ.filter fun i : Fin n ↦ Even i.val).image (pathAdjEigenvalue n) : Set ℝ) := by
    rw [mainEigenvalues_pathGraph_eq]
    ext α
    simp
  have hcard : (Finset.univ.filter fun i : Fin n ↦ Even i.val).card = (n + 1) / 2 := by
    have himg : (Finset.univ.filter fun i : Fin n ↦ Even i.val) =
        Finset.univ.image (fun k : Fin ((n + 1) / 2) ↦ ⟨2 * k.val, by omega⟩) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Fin.ext_iff]
      refine ⟨fun ⟨k, hk⟩ ↦ ?_, ?_⟩
      · have hilt := i.isLt
        exact ⟨⟨k, by omega⟩, by dsimp; omega⟩
      · rintro ⟨k, hki⟩
        exact ⟨k.val, by omega⟩
    rw [himg, Finset.card_image_of_injective _ (fun a b h ↦ Fin.ext (by
      have := congrArg Fin.val h; dsimp at this; omega)), Finset.card_fin]
  rw [hset, Set.ncard_coe_finset,
    Finset.card_image_of_injective _ (pathAdjEigenvalue_strictAnti n).injective, hcard]

end MainEigenvalues

/-! ### 5. Concrete Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- On `pathGraph 3`, index `0` (`λ₀ = √2`) is a main eigenvalue. -/
theorem isMainEigenvalue_pathAdjEigenvalue_three_zero :
    (pathGraph 3).IsMainEigenvalue (pathAdjEigenvalue 3 0) :=
  (isMainEigenvalue_pathAdjEigenvalue_iff 3 0).mpr (by decide)

/-- On `pathGraph 3`, index `1` (`λ₁ = 0`) is not a main eigenvalue. -/
theorem not_isMainEigenvalue_pathAdjEigenvalue_three_one :
    ¬ (pathGraph 3).IsMainEigenvalue (pathAdjEigenvalue 3 1) :=
  mt (isMainEigenvalue_pathAdjEigenvalue_iff 3 1).mp (by decide)

/-- On `pathGraph 3`, index `2` (`λ₂ = -√2`) is a main eigenvalue. -/
theorem isMainEigenvalue_pathAdjEigenvalue_three_two :
    (pathGraph 3).IsMainEigenvalue (pathAdjEigenvalue 3 2) :=
  (isMainEigenvalue_pathAdjEigenvalue_iff 3 2).mpr (by decide)

/-- At `n = 5, i = 2`, the Lagrange tail angle equals `5π / 4 > π`, demonstrating why the `< π`
shortcut would fail. -/
theorem pi_lt_lagrange_angle_five_two :
    Real.pi < (5 : ℝ) * (((2 : Fin 5).val : ℝ) + 1) * Real.pi / (2 * ((5 : ℕ) + 1)) := by
  have hval : (5 : ℝ) * (((2 : Fin 5).val : ℝ) + 1) * Real.pi / (2 * ((5 : ℕ) + 1)) =
      5 * Real.pi / 4 := by
    rw [show (2 : Fin 5).val = 2 from rfl]
    push_cast
    ring
  rw [hval]
  linarith [Real.pi_pos]

/-- Nonvanishing witness at `n = 5, i = 2`: `sin (15π / 12) = sin (5π / 4) ≠ 0`. -/
theorem sin_lagrange_angle_five_two_ne_zero :
    Real.sin ((5 : ℝ) * (((2 : Fin 5).val : ℝ) + 1) * Real.pi / (2 * ((5 : ℕ) + 1))) ≠ 0 :=
  sin_lagrange_tail_ne_zero 5 2

/-- On `pathGraph 5`, the eigenvector `pathAdjEigenvec 5 2` has nonzero coordinate sum. -/
theorem sum_pathAdjEigenvec_five_two_ne_zero :
    ∑ k : Fin 5, pathAdjEigenvec 5 2 k ≠ 0 :=
  mt (sum_pathAdjEigenvec_eq_zero_iff 5 2).mp (by decide)

/-- On `pathGraph 5`, index `2` gives a main eigenvalue despite the Lagrange tail angle exceeding
`π`. -/
theorem isMainEigenvalue_pathAdjEigenvalue_five_two :
    (pathGraph 5).IsMainEigenvalue (pathAdjEigenvalue 5 2) :=
  (isMainEigenvalue_pathAdjEigenvalue_iff 5 2).mpr (by decide)

end Witnesses

end SimpleGraph
