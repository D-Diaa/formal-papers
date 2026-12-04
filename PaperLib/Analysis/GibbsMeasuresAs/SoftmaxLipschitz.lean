module

public import PaperLib.Analysis.GibbsMeasuresAs.LogSumExp

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Lipschitz Regularity and Ground-State Concentration of Softmax Weights

This module develops quantitative concentration and Lipschitz regularity bounds for finite softmax
and softmin (Boltzmann) probability weights on `Finset ι`, building on
`PaperLib.Analysis.GibbsMeasuresAs.LogSumExp`:

1. **Uniform argmin distribution (`Finset.argminDist`)**: the uniform probability measure supported
   on the ground-state (minimizer) set `{j ∈ s | z j = s.inf' hs z}`, with shift invariance,
   constant evaluation, simplex normalization, and unique-minimizer collapse.
2. **Softmin weights and exponential ground-state concentration (`Finset.softminWeights`)**: basic
   API for inverse-temperature softmin weights `s.softmax (fun j ↦ -(β * z j))`, exact equality with
   `Finset.argminDist` on constant functions, and sharp `L¹` and `L²` exponential concentration
   bounds controlled by the spectral gap between ground states and excited states.
3. **Gao–Pavel Lipschitz continuity (`L²`, `L¹`, `L^∞`)**: exact directional derivative of
   `Finset.softmax` along affine paths, variance-based Euclidean Jacobian contraction on the finite
   simplex, `1`-Lipschitzness of `Finset.softmax` in `L²`, `β`-Lipschitzness of
   `Finset.softminWeights β` in `L²`, derived `L¹` and `L^∞` bounds, and the `Fintype` `Finset.univ`
   sup-norm specialization.
4. **Concrete `Fin 2` witnesses**: unique-minimizer and tied-minimizer evaluations of
   `Finset.argminDist`, together with strict pointwise and `L¹` separation between
   `Finset.softminWeights` at `β = 1` and `Finset.argminDist`.

## Main declarations

- `Finset.argminDist`, `Finset.argminDist_def`, `Finset.argminDist_empty`,
  `Finset.argminDist_of_notMem`, `Finset.argminDist_apply_of_eq_inf'`,
  `Finset.argminDist_apply_of_ne_inf'`, `Finset.argminDist_nonneg`, `Finset.argminDist_le_one`,
  `Finset.sum_argminDist`, `Finset.isSimplexWeightOn_argminDist`, `Finset.argminDist_const`,
  `Finset.argminDist_add_const`, `Finset.argminDist_unique`: uniform probability distribution over
  the finite minimizer set and its basic structural API.
- `Finset.softminWeights`, `Finset.softminWeights_def`, `Finset.softminWeights_apply`,
  `Finset.softminWeights_empty`, `Finset.softminWeights_nonneg`, `Finset.softminWeights_pos`,
  `Finset.softminWeights_le_one`, `Finset.sum_softminWeights`,
  `Finset.isSimplexWeightOn_softminWeights`, `Finset.softminWeights_zero_beta`,
  `Finset.softminWeights_const`, `Finset.softminWeights_add_const`: inverse-temperature softmin
  (Boltzmann) weights and their API.
- `Finset.softminWeights_eq_argminDist_of_const`,
  `Finset.sum_abs_softminWeights_sub_argminDist_le_sharp`,
  `Finset.sum_abs_softminWeights_sub_argminDist_le`,
  `Finset.sqrt_sum_sq_softminWeights_sub_argminDist_le`: constant-energy equality and quantitative
  sharp `L¹` and `L²` exponential concentration bounds toward `Finset.argminDist`.
- `Finset.hasDerivAt_softmax_affine`, `Finset.sum_sq_simplexWeight_mul_sub_mean_le`,
  `Finset.sqrt_sum_sq_softmax_sub_le`, `Finset.sqrt_sum_sq_softminWeights_sub_le`,
  `Finset.sum_abs_softminWeights_sub_le_l1`, `Finset.sum_abs_softminWeights_sub_le_sup`,
  `Finset.sum_abs_softminWeights_univ_sub_le_norm`: affine-path derivative, simplex Jacobian norm
  contraction, and Gao–Pavel `L²`, `L¹`, and `L^∞` Lipschitz bounds.
- `Finset.argminDist_fin2_unique`, `Finset.argminDist_fin2_tied`,
  `Finset.softminWeights_fin2_strict_separation`: concrete `Fin 2` positive and separation
  witnesses.

## Source correspondence

- Section (`\label{sec:softmax_lipschitz_argmin}`): Lipschitz regularity and ground-state
  concentration of softmax weights (`SoftmaxLipschitz.tex`).
- Definition (`\label{def:argmin_dist_softmin_weights}`): `Finset.argminDist`,
  `Finset.argminDist_def`, `Finset.argminDist_empty`, `Finset.argminDist_of_notMem`,
  `Finset.argminDist_apply_of_eq_inf'`, `Finset.argminDist_apply_of_ne_inf'`,
  `Finset.argminDist_nonneg`, `Finset.argminDist_le_one`, `Finset.sum_argminDist`,
  `Finset.isSimplexWeightOn_argminDist`, `Finset.argminDist_const`, `Finset.argminDist_add_const`,
  `Finset.argminDist_unique`, `Finset.softminWeights`, `Finset.softminWeights_def`,
  `Finset.softminWeights_apply`, `Finset.softminWeights_empty`, `Finset.softminWeights_nonneg`,
  `Finset.softminWeights_pos`, `Finset.softminWeights_le_one`, `Finset.sum_softminWeights`,
  `Finset.isSimplexWeightOn_softminWeights`, `Finset.softminWeights_zero_beta`,
  `Finset.softminWeights_const`, `Finset.softminWeights_add_const`.
- Theorem (`\label{thm:softmin_argmin_exp_bound}`):
  `Finset.softminWeights_eq_argminDist_of_const`,
  `Finset.sum_abs_softminWeights_sub_argminDist_le_sharp`,
  `Finset.sum_abs_softminWeights_sub_argminDist_le`,
  `Finset.sqrt_sum_sq_softminWeights_sub_argminDist_le`.
- Theorem (`\label{thm:softmax_l2_l1_lipschitz}`): `Finset.hasDerivAt_softmax_affine`,
  `Finset.sum_sq_simplexWeight_mul_sub_mean_le`, `Finset.sqrt_sum_sq_softmax_sub_le`,
  `Finset.sqrt_sum_sq_softminWeights_sub_le`, `Finset.sum_abs_softminWeights_sub_le_l1`,
  `Finset.sum_abs_softminWeights_sub_le_sup`, `Finset.sum_abs_softminWeights_univ_sub_le_norm`.
- Example (`\label{ex:softmax_lipschitz_fin2}`): `Finset.argminDist_fin2_unique`,
  `Finset.argminDist_fin2_tied`, `Finset.softminWeights_fin2_strict_separation`.
-/

@[expose] public section

namespace Finset

section ArgminDist

variable {ι : Type*}

/-! ### Uniform argmin distribution (`Finset.argminDist`) -/

/-- The uniform probability distribution supported on the minimizers of `z : ι → ℝ` over a finite
set `s : Finset ι`. On `s = ∅`, or outside the minimizer subset of `s`, it evaluates to `0`. -/
noncomputable def argminDist (s : Finset ι) (z : ι → ℝ) (i : ι) : ℝ := by
  classical
  exact if h : s.Nonempty then
    if i ∈ s ∧ z i = s.inf' h z then (({j ∈ s | z j = s.inf' h z}).card : ℝ)⁻¹ else 0
  else 0

/-- Definitional expansion of `Finset.argminDist` via `Set.indicator` on the ground-state set. -/
lemma argminDist_def (s : Finset ι) (z : ι → ℝ) (i : ι) :
    s.argminDist z i =
      if h : s.Nonempty then
        Set.indicator {j ∈ (s : Set ι) | z j = s.inf' h z}
          (fun _ ↦ (({j ∈ s | z j = s.inf' h z}).card : ℝ)⁻¹) i
      else 0 := by
  classical
  by_cases h : s.Nonempty
  · simp [argminDist, h, Set.indicator]
  · simp [argminDist, h]

/-- On the empty `Finset`, `Finset.argminDist` is identically `0`. -/
@[simp, grind =]
lemma argminDist_empty (z : ι → ℝ) : (∅ : Finset ι).argminDist z = 0 := by
  ext i
  simp [argminDist_def]

/-- Outside `s`, `s.argminDist z` evaluates to `0`. -/
theorem argminDist_of_notMem {s : Finset ι} (z : ι → ℝ) {i : ι} (hi : i ∉ s) :
    s.argminDist z i = 0 := by
  rw [argminDist_def]
  split_ifs
  · simp [Set.indicator, hi]
  · rfl

/-- At a minimizer `i ∈ s` satisfying `z i = s.inf' hs z`, `s.argminDist z i` equals the reciprocal
cardinality of the minimizer subset `{j ∈ s | z j = s.inf' hs z}`. -/
theorem argminDist_apply_of_eq_inf' {s : Finset ι} (hs : s.Nonempty) (z : ι → ℝ) {i : ι}
    (hi : i ∈ s) (hmin : z i = s.inf' hs z) :
    s.argminDist z i = (({j ∈ s | z j = s.inf' hs z}).card : ℝ)⁻¹ := by
  simp [argminDist_def, hs, hi, hmin]

/-- At any index `i` where `z i ≠ s.inf' hs z`, `s.argminDist z i` equals `0`. -/
theorem argminDist_apply_of_ne_inf' {s : Finset ι} (hs : s.Nonempty) (z : ι → ℝ) {i : ι}
    (hne : z i ≠ s.inf' hs z) :
    s.argminDist z i = 0 := by
  simp [argminDist_def, hs, hne]

private lemma card_filter_eq_inf'_pos {s : Finset ι} (hs : s.Nonempty) (z : ι → ℝ) :
    0 < ({j ∈ s | z j = s.inf' hs z}).card := by
  obtain ⟨i₀, hi₀, hmin⟩ := s.exists_mem_eq_inf' hs z
  exact card_pos.mpr ⟨i₀, mem_filter.mpr ⟨hi₀, hmin.symm⟩⟩

/-- Values of `Finset.argminDist` are nonnegative for all `s`, `z`, and `i`. -/
theorem argminDist_nonneg (s : Finset ι) (z : ι → ℝ) (i : ι) :
    0 ≤ s.argminDist z i := by
  rw [argminDist_def]
  split_ifs with hs
  · exact Set.indicator_nonneg (fun _ _ ↦ inv_nonneg.mpr (Nat.cast_nonneg _)) i
  · exact le_rfl

/-- Values of `Finset.argminDist` are at most `1` for all `s`, `z`, and `i`. -/
theorem argminDist_le_one (s : Finset ι) (z : ι → ℝ) (i : ι) :
    s.argminDist z i ≤ 1 := by
  by_cases hs : s.Nonempty
  · by_cases hi : i ∈ s
    · by_cases hmin : z i = s.inf' hs z
      · rw [argminDist_apply_of_eq_inf' hs z hi hmin]
        exact inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr (card_filter_eq_inf'_pos hs z))
      · rw [argminDist_apply_of_ne_inf' hs z hmin]
        exact zero_le_one
    · rw [argminDist_of_notMem z hi]
      exact zero_le_one
  · rw [not_nonempty_iff_eq_empty.mp hs, argminDist_empty, Pi.zero_apply]
    exact zero_le_one

/-- On a nonempty finite set `s`, `s.argminDist z` sums to `1`. -/
@[simp, grind =]
theorem sum_argminDist {s : Finset ι} (hs : s.Nonempty) (z : ι → ℝ) :
    ∑ i ∈ s, s.argminDist z i = 1 := by
  set s₀ := {j ∈ s | z j = s.inf' hs z}
  have hk_ne : (s₀.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (card_filter_eq_inf'_pos hs z).ne'
  rw [← sum_filter_add_sum_filter_not s (fun j ↦ z j = s.inf' hs z)]
  have h0 : ∑ i ∈ s₀, s.argminDist z i = 1 := by
    calc
      ∑ i ∈ s₀, s.argminDist z i
        = ∑ _ ∈ s₀, (s₀.card : ℝ)⁻¹ :=
          sum_congr rfl fun i hi ↦
            argminDist_apply_of_eq_inf' hs z (mem_filter.mp hi).1 (mem_filter.mp hi).2
      _ = (s₀.card : ℝ) * (s₀.card : ℝ)⁻¹ := by rw [sum_const, nsmul_eq_mul]
      _ = 1 := mul_inv_cancel₀ hk_ne
  have h1 : ∑ i ∈ {j ∈ s | ¬ z j = s.inf' hs z}, s.argminDist z i = 0 :=
    sum_eq_zero fun i hi ↦ argminDist_apply_of_ne_inf' hs z (mem_filter.mp hi).2
  rw [h0, h1, add_zero]

/-- On a nonempty finite set `s`, `s.argminDist z` is a probability simplex weight on `s`. -/
theorem isSimplexWeightOn_argminDist {s : Finset ι} (hs : s.Nonempty) (z : ι → ℝ) :
    s.IsSimplexWeightOn (s.argminDist z) :=
  ⟨fun i _ ↦ s.argminDist_nonneg z i, sum_argminDist hs z⟩

/-- On a nonempty finite set `s`, `Finset.argminDist` of a constant function `c` is the uniform
weight `(s.card : ℝ)⁻¹` at every `i ∈ s`. -/
theorem argminDist_const {s : Finset ι} (hs : s.Nonempty) (c : ℝ) {i : ι} (hi : i ∈ s) :
    s.argminDist (fun _ ↦ c) i = (s.card : ℝ)⁻¹ := by
  have hinf : s.inf' hs (fun _ ↦ c) = c := inf'_const hs c
  rw [argminDist_apply_of_eq_inf' hs (fun _ ↦ c) hi hinf.symm]
  have hfilt : {j ∈ s | c = s.inf' hs (fun _ ↦ c)} = s := by
    ext j
    simp [hinf]
  rw [hfilt]

private lemma inf'_add_const {s : Finset ι} (hs : s.Nonempty) (z : ι → ℝ) (c : ℝ) :
    s.inf' hs (fun j ↦ z j + c) = s.inf' hs z + c := by
  refine le_antisymm ?_ (le_inf' hs _ fun j hj ↦ by linarith [inf'_le z hj])
  obtain ⟨i₀, hi₀, hmin⟩ := s.exists_mem_eq_inf' hs z
  calc
    s.inf' hs (fun j ↦ z j + c) ≤ z i₀ + c := inf'_le (fun j ↦ z j + c) hi₀
    _ = s.inf' hs z + c := by rw [hmin]

/-- Adding a constant `c` to every value of `z` leaves `s.argminDist` unchanged. -/
@[simp]
theorem argminDist_add_const (s : Finset ι) (z : ι → ℝ) (c : ℝ) :
    s.argminDist (fun j ↦ z j + c) = s.argminDist z := by
  ext i
  by_cases hs : s.Nonempty
  · have hinf := inf'_add_const hs z c
    by_cases hi : i ∈ s
    · by_cases hmin : z i = s.inf' hs z
      · have hmin' : z i + c = s.inf' hs (fun j ↦ z j + c) := by rw [hinf, hmin]
        rw [argminDist_apply_of_eq_inf' hs _ hi hmin', argminDist_apply_of_eq_inf' hs z hi hmin]
        have hfilt :
            {j ∈ s | z j + c = s.inf' hs (fun k ↦ z k + c)} = {j ∈ s | z j = s.inf' hs z} := by
          ext j
          simp [hinf]
        rw [hfilt]
      · have hne' : z i + c ≠ s.inf' hs (fun j ↦ z j + c) := by
          rw [hinf]
          exact fun h ↦ hmin (add_right_cancel h)
        rw [argminDist_apply_of_ne_inf' hs _ hne', argminDist_apply_of_ne_inf' hs z hmin]
    · rw [argminDist_of_notMem _ hi, argminDist_of_notMem z hi]
  · rw [not_nonempty_iff_eq_empty.mp hs, argminDist_empty, argminDist_empty]

/-- If `a ∈ s` is the unique strict minimizer of `z` on `s`, then `s.argminDist z` is the point mass
at `a`: it equals `1` at `a` and `0` at every `i ≠ a`. -/
theorem argminDist_unique {s : Finset ι} {z : ι → ℝ} {a : ι} (ha : a ∈ s)
    (huniq : ∀ j ∈ s, j ≠ a → z a < z j) :
    s.argminDist z a = 1 ∧ ∀ i, i ≠ a → s.argminDist z i = 0 := by
  have hs : s.Nonempty := ⟨a, ha⟩
  have hinf : s.inf' hs z = z a := by
    refine le_antisymm (inf'_le z ha) (le_inf' hs z fun j hj ↦ ?_)
    by_cases hja : j = a
    · exact hja ▸ le_rfl
    · exact (huniq j hj hja).le
  have hfilt : {j ∈ s | z j = s.inf' hs z} = {a} := by
    ext j
    simp only [mem_filter, mem_singleton, hinf]
    refine ⟨fun ⟨hj, hzj⟩ ↦ ?_, ?_⟩
    · by_contra hne
      exact (huniq j hj hne).ne' hzj
    · rintro rfl
      exact ⟨ha, rfl⟩
  refine ⟨?_, fun i hi ↦ ?_⟩
  · rw [argminDist_apply_of_eq_inf' hs z ha hinf.symm, hfilt, card_singleton]
    norm_num
  · by_cases his : i ∈ s
    · exact argminDist_apply_of_ne_inf' hs z (by rw [hinf]; exact (huniq i his hi).ne')
    · exact argminDist_of_notMem z his

end ArgminDist

section SoftminConcentration

variable {ι : Type*}

/-! ### Softmin weights and exponential concentration onto `Finset.argminDist` -/

/-- The inverse-temperature `β` softmin (Gibbs–Boltzmann) probability weight
`exp (-(β * z i)) / ∑ j ∈ s, exp (-(β * z j))` on `s : Finset ι`. -/
noncomputable def softminWeights (s : Finset ι) (β : ℝ) (z : ι → ℝ) (i : ι) : ℝ :=
  s.softmax (fun j ↦ -(β * z j)) i

/-- Function-level definitional expansion of `Finset.softminWeights`. -/
lemma softminWeights_def (s : Finset ι) (β : ℝ) (z : ι → ℝ) :
    s.softminWeights β z = s.softmax (fun j ↦ -(β * z j)) :=
  rfl

/-- Pointwise evaluation formula for `Finset.softminWeights`. -/
lemma softminWeights_apply (s : Finset ι) (β : ℝ) (z : ι → ℝ) (i : ι) :
    s.softminWeights β z i = Real.exp (-(β * z i)) / ∑ j ∈ s, Real.exp (-(β * z j)) :=
  s.softmax_apply (fun j ↦ -(β * z j)) i

/-- On the empty `Finset`, `Finset.softminWeights` is identically `0`. -/
@[simp, grind =]
lemma softminWeights_empty (β : ℝ) (z : ι → ℝ) :
    (∅ : Finset ι).softminWeights β z = 0 := by
  rw [softminWeights_def, softmax_empty]

/-- Softmin weights are nonnegative for all `s`, `β`, `z`, and `i`. -/
theorem softminWeights_nonneg (s : Finset ι) (β : ℝ) (z : ι → ℝ) (i : ι) :
    0 ≤ s.softminWeights β z i :=
  s.softmax_nonneg (fun j ↦ -(β * z j)) i

/-- On a nonempty finite set `s`, every softmin weight `s.softminWeights β z i` is strictly
positive. -/
theorem softminWeights_pos {s : Finset ι} (hs : s.Nonempty) (β : ℝ) (z : ι → ℝ) (i : ι) :
    0 < s.softminWeights β z i :=
  softmax_pos hs (fun j ↦ -(β * z j)) i

/-- At every member `i ∈ s`, the softmin weight `s.softminWeights β z i` is at most `1`. -/
theorem softminWeights_le_one {s : Finset ι} (β : ℝ) (z : ι → ℝ) {i : ι} (hi : i ∈ s) :
    s.softminWeights β z i ≤ 1 :=
  softmax_le_one (fun j ↦ -(β * z j)) hi

/-- Softmin weights sum to `1` over any nonempty finite set `s`. -/
@[simp, grind =]
theorem sum_softminWeights {s : Finset ι} (hs : s.Nonempty) (β : ℝ) (z : ι → ℝ) :
    ∑ i ∈ s, s.softminWeights β z i = 1 :=
  sum_softmax hs (fun j ↦ -(β * z j))

/-- On a nonempty finite set `s`, `s.softminWeights β z` is a probability simplex weight on `s`. -/
theorem isSimplexWeightOn_softminWeights {s : Finset ι} (hs : s.Nonempty) (β : ℝ) (z : ι → ℝ) :
    s.IsSimplexWeightOn (s.softminWeights β z) :=
  isSimplexWeightOn_softmax hs (fun j ↦ -(β * z j))

/-- At inverse temperature `β = 0` on a nonempty finite set `s`, `s.softminWeights 0 z` is the
uniform weight `(s.card : ℝ)⁻¹`. -/
theorem softminWeights_zero_beta {s : Finset ι} (hs : s.Nonempty) (z : ι → ℝ) (i : ι) :
    s.softminWeights 0 z i = (s.card : ℝ)⁻¹ := by
  have hzero : (fun j ↦ -((0 : ℝ) * z j)) = fun _ ↦ (0 : ℝ) := by
    ext j
    simp
  rw [softminWeights_def, hzero, softmax_const hs 0 i]

/-- On a nonempty finite set `s`, `s.softminWeights β` of a constant function `c` is the uniform
weight `(s.card : ℝ)⁻¹`. -/
theorem softminWeights_const {s : Finset ι} (hs : s.Nonempty) (β c : ℝ) (i : ι) :
    s.softminWeights β (fun _ ↦ c) i = (s.card : ℝ)⁻¹ :=
  softmax_const hs (-(β * c)) i

/-- Adding a constant `c` to every value of `z` leaves `s.softminWeights β` unchanged. -/
@[simp]
theorem softminWeights_add_const (s : Finset ι) (β : ℝ) (z : ι → ℝ) (c : ℝ) :
    s.softminWeights β (fun j ↦ z j + c) = s.softminWeights β z := by
  have hshift : (fun j ↦ -(β * (z j + c))) = fun j ↦ -(β * z j) + -(β * c) := by
    ext j
    ring
  rw [softminWeights_def, softminWeights_def, hshift, softmax_add_const]

/-- If `z` is constant on `s`, then `s.softminWeights β z` agrees pointwise on `s` with
`s.argminDist z` for every inverse temperature `β : ℝ`. -/
theorem softminWeights_eq_argminDist_of_const {s : Finset ι} (β : ℝ) {z : ι → ℝ}
    (hconst : ∀ i ∈ s, ∀ j ∈ s, z i = z j) {i : ι} (hi : i ∈ s) :
    s.softminWeights β z i = s.argminDist z i := by
  have hs : s.Nonempty := ⟨i, hi⟩
  have hsoft : s.softminWeights β z i = (s.card : ℝ)⁻¹ := by
    rw [softminWeights_apply]
    have hsum : ∑ j ∈ s, Real.exp (-(β * z j)) = (s.card : ℝ) * Real.exp (-(β * z i)) := by
      calc
        ∑ j ∈ s, Real.exp (-(β * z j))
          = ∑ _ ∈ s, Real.exp (-(β * z i)) :=
            sum_congr rfl fun j hj ↦ by rw [hconst j hj i hi]
        _ = (s.card : ℝ) * Real.exp (-(β * z i)) := by rw [sum_const, nsmul_eq_mul]
    rw [hsum, div_mul_eq_div_div_swap, div_self (Real.exp_ne_zero _), one_div]
  have harg : s.argminDist z i = (s.card : ℝ)⁻¹ := by
    have hinf : s.inf' hs z = z i :=
      le_antisymm (inf'_le z hi) (le_inf' hs z fun j hj ↦ (hconst i hi j hj).le)
    rw [argminDist_apply_of_eq_inf' hs z hi hinf.symm]
    have hfilt : {j ∈ s | z j = s.inf' hs z} = s := by
      ext j
      simp only [mem_filter, hinf, and_iff_left_iff_imp]
      exact fun hj ↦ hconst j hj i hi
    rw [hfilt]
  rw [hsoft, harg]

/-- Sharp exponential `L¹` concentration bound between `Finset.softminWeights` and
`Finset.argminDist`: if every non-minimizer in `s` lies at least `δ` above `s.inf' hs z` and
`0 ≤ β`, then the `L¹` discrepancy is bounded by
`2 * ((s.card - k) / k) * exp (-(β * δ))`, where `k` is the number of minimizers in `s`. -/
theorem sum_abs_softminWeights_sub_argminDist_le_sharp {s : Finset ι} (hs : s.Nonempty) {β : ℝ}
    (hβ : 0 ≤ β) (z : ι → ℝ) {δ : ℝ}
    (hgap : ∀ i ∈ s, z i ≠ s.inf' hs z → s.inf' hs z + δ ≤ z i) :
    ∑ i ∈ s, |s.softminWeights β z i - s.argminDist z i| ≤
      2 * (((s.card : ℝ) - (({j ∈ s | z j = s.inf' hs z}).card : ℝ)) /
        (({j ∈ s | z j = s.inf' hs z}).card : ℝ)) * Real.exp (-(β * δ)) := by
  set m : ℝ := s.inf' hs z
  set s₀ : Finset ι := {j ∈ s | z j = m}
  set s₁ : Finset ι := {j ∈ s | ¬ z j = m}
  set k : ℝ := (s₀.card : ℝ)
  set R : ℝ := ∑ j ∈ s₁, Real.exp (-(β * (z j - m)))
  have hk_pos : 0 < k := Nat.cast_pos.mpr (card_filter_eq_inf'_pos hs z)
  have hR_nonneg : 0 ≤ R := sum_nonneg fun _ _ ↦ Real.exp_nonneg _
  have hkR_pos : 0 < k + R := by linarith
  have hcard_split : (s₁.card : ℝ) = (s.card : ℝ) - k := by
    have hnat : s₀.card + s₁.card = s.card :=
      s.card_filter_add_card_filter_not (fun j ↦ z j = m)
    have hcast : (s₀.card : ℝ) + (s₁.card : ℝ) = (s.card : ℝ) := by exact_mod_cast hnat
    linarith
  have hZ : ∑ j ∈ s, Real.exp (-(β * (z j - m))) = k + R := by
    rw [← sum_filter_add_sum_filter_not s (fun j ↦ z j = m)]
    congr 1
    calc
      ∑ j ∈ s₀, Real.exp (-(β * (z j - m)))
        = ∑ _ ∈ s₀, (1 : ℝ) := sum_congr rfl fun j hj ↦ by
            rw [(mem_filter.mp hj).2, sub_self, mul_zero, neg_zero, Real.exp_zero]
      _ = k := by rw [sum_const, nsmul_eq_mul, mul_one]
  have hsoft_shift (i : ι) :
      s.softminWeights β z i = Real.exp (-(β * (z i - m))) / (k + R) := by
    have hsh := congr_fun (s.softminWeights_add_const β z (-m)) i
    rw [← hsh, softminWeights_apply]
    simp only [← sub_eq_add_neg, hZ]
  have hsum_s₀ :
      ∑ i ∈ s₀, |s.softminWeights β z i - s.argminDist z i| = R / (k + R) := by
    have hterm (i : ι) (hi : i ∈ s₀) :
        |s.softminWeights β z i - s.argminDist z i| = R / (k * (k + R)) := by
      have hi' := mem_filter.mp hi
      rw [hsoft_shift i, hi'.2, sub_self, mul_zero, neg_zero, Real.exp_zero,
        argminDist_apply_of_eq_inf' hs z hi'.1 hi'.2]
      have hle : 1 / (k + R) ≤ k⁻¹ := by
        rw [one_div]
        exact inv_anti₀ hk_pos (by linarith)
      rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
      field_simp [hk_pos.ne', hkR_pos.ne']
      ring
    calc
      ∑ i ∈ s₀, |s.softminWeights β z i - s.argminDist z i|
        = ∑ _ ∈ s₀, (R / (k * (k + R))) := sum_congr rfl hterm
      _ = k * (R / (k * (k + R))) := by rw [sum_const, nsmul_eq_mul]
      _ = R / (k + R) := by field_simp [hk_pos.ne', hkR_pos.ne']
  have hsum_s₁ :
      ∑ i ∈ s₁, |s.softminWeights β z i - s.argminDist z i| = R / (k + R) := by
    calc
      ∑ i ∈ s₁, |s.softminWeights β z i - s.argminDist z i|
        = ∑ i ∈ s₁, Real.exp (-(β * (z i - m))) / (k + R) := by
            refine sum_congr rfl fun i hi ↦ ?_
            have hi' := mem_filter.mp hi
            rw [argminDist_apply_of_ne_inf' hs z hi'.2, sub_zero,
              abs_of_nonneg (s.softminWeights_nonneg β z i), hsoft_shift i]
      _ = R / (k + R) := by rw [← sum_div]
  have htotal :
      ∑ i ∈ s, |s.softminWeights β z i - s.argminDist z i| = 2 * R / (k + R) := by
    rw [← sum_filter_add_sum_filter_not s (fun j ↦ z j = m), hsum_s₀, hsum_s₁]
    ring
  have hR_le : R ≤ ((s.card : ℝ) - k) * Real.exp (-(β * δ)) := by
    calc
      R ≤ ∑ _ ∈ s₁, Real.exp (-(β * δ)) := by
            refine sum_le_sum fun i hi ↦ Real.exp_le_exp.mpr (neg_le_neg ?_)
            have hi' := mem_filter.mp hi
            exact mul_le_mul_of_nonneg_left (by linarith [hgap i hi'.1 hi'.2]) hβ
      _ = (s₁.card : ℝ) * Real.exp (-(β * δ)) := by rw [sum_const, nsmul_eq_mul]
      _ = ((s.card : ℝ) - k) * Real.exp (-(β * δ)) := by rw [hcard_split]
  rw [htotal]
  calc
    2 * R / (k + R) ≤ 2 * R / k :=
      div_le_div_of_nonneg_left (by linarith) hk_pos (by linarith)
    _ ≤ 2 * (((s.card : ℝ) - k) * Real.exp (-(β * δ))) / k :=
      div_le_div_of_nonneg_right (by linarith) hk_pos.le
    _ = 2 * (((s.card : ℝ) - k) / k) * Real.exp (-(β * δ)) := by ring

/-- Uniform exponential `L¹` concentration bound between `Finset.softminWeights` and
`Finset.argminDist`: under a spectral gap `δ` above `s.inf' hs z` and `0 ≤ β`, the `L¹` error is
at most `2 * s.card * exp (-(β * δ))`. -/
theorem sum_abs_softminWeights_sub_argminDist_le {s : Finset ι} (hs : s.Nonempty) {β : ℝ}
    (hβ : 0 ≤ β) (z : ι → ℝ) {δ : ℝ}
    (hgap : ∀ i ∈ s, z i ≠ s.inf' hs z → s.inf' hs z + δ ≤ z i) :
    ∑ i ∈ s, |s.softminWeights β z i - s.argminDist z i| ≤
      2 * (s.card : ℝ) * Real.exp (-(β * δ)) := by
  set k : ℝ := (({j ∈ s | z j = s.inf' hs z}).card : ℝ)
  have hk_one : 1 ≤ k := Nat.one_le_cast.mpr (card_filter_eq_inf'_pos hs z)
  have hk_le : k ≤ (s.card : ℝ) := Nat.cast_le.mpr (card_filter_le s _)
  have hfrac : ((s.card : ℝ) - k) / k ≤ (s.card : ℝ) := by
    calc
      ((s.card : ℝ) - k) / k ≤ (s.card : ℝ) / k :=
        div_le_div_of_nonneg_right (by linarith) (by linarith)
      _ ≤ (s.card : ℝ) := div_le_self (Nat.cast_nonneg _) hk_one
  exact (sum_abs_softminWeights_sub_argminDist_le_sharp hs hβ z hgap).trans
    (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_nonneg _))

private lemma sqrt_sum_sq_le_sum_abs (s : Finset ι) (u : ι → ℝ) :
    Real.sqrt (∑ i ∈ s, (u i) ^ 2) ≤ ∑ i ∈ s, |u i| := by
  have hsq : ∑ i ∈ s, (u i) ^ 2 ≤ (∑ i ∈ s, |u i|) ^ 2 := by
    calc
      ∑ i ∈ s, (u i) ^ 2 = ∑ i ∈ s, |u i| ^ 2 := sum_congr rfl fun i _ ↦ (sq_abs (u i)).symm
      _ ≤ (∑ i ∈ s, |u i|) ^ 2 := sum_sq_le_sq_sum_of_nonneg fun i _ ↦ abs_nonneg (u i)
  calc
    Real.sqrt (∑ i ∈ s, (u i) ^ 2) ≤ Real.sqrt ((∑ i ∈ s, |u i|) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = ∑ i ∈ s, |u i| := Real.sqrt_sq (sum_nonneg fun i _ ↦ abs_nonneg (u i))

/-- Exponential `L²` concentration bound between `Finset.softminWeights` and `Finset.argminDist`:
under a spectral gap `δ` above `s.inf' hs z` and `0 ≤ β`, the Euclidean error is at most
`2 * s.card * exp (-(β * δ))`. -/
theorem sqrt_sum_sq_softminWeights_sub_argminDist_le {s : Finset ι} (hs : s.Nonempty) {β : ℝ}
    (hβ : 0 ≤ β) (z : ι → ℝ) {δ : ℝ}
    (hgap : ∀ i ∈ s, z i ≠ s.inf' hs z → s.inf' hs z + δ ≤ z i) :
    Real.sqrt (∑ i ∈ s, (s.softminWeights β z i - s.argminDist z i) ^ 2) ≤
      2 * (s.card : ℝ) * Real.exp (-(β * δ)) :=
  (sqrt_sum_sq_le_sum_abs s _).trans (sum_abs_softminWeights_sub_argminDist_le hs hβ z hgap)

end SoftminConcentration

section Lipschitz

variable {ι : Type*}

/-! ### Gao–Pavel Lipschitz continuity of `Finset.softmax` and `Finset.softminWeights` -/

/-- Exact 1D derivative of `Finset.softmax` along an affine line `τ ↦ w + τ • v` on a nonempty
finite set `s`: at every `t : ℝ`, the `i`-th coordinate has derivative
`p i * (v i - ∑ j ∈ s, p j * v j)` where `p = s.softmax (fun j ↦ w j + t * v j)`. -/
theorem hasDerivAt_softmax_affine {s : Finset ι} (hs : s.Nonempty) (w v : ι → ℝ) (i : ι)
    (t : ℝ) :
    HasDerivAt (fun τ ↦ s.softmax (fun j ↦ w j + τ * v j) i)
      (s.softmax (fun j ↦ w j + t * v j) i *
        (v i - ∑ j ∈ s, s.softmax (fun k ↦ w k + t * v k) j * v j)) t := by
  have hexp (j : ι) :
      HasDerivAt (fun τ ↦ Real.exp (w j + τ * v j)) (Real.exp (w j + t * v j) * v j) t := by
    have hlin : HasDerivAt (fun τ ↦ w j + τ * v j) (v j) t := by
      simpa using ((hasDerivAt_id t).mul_const (v j)).const_add (w j)
    exact hlin.exp
  have hsum :
      HasDerivAt (fun τ ↦ ∑ j ∈ s, Real.exp (w j + τ * v j))
        (∑ j ∈ s, Real.exp (w j + t * v j) * v j) t :=
    HasDerivAt.fun_sum fun j _ ↦ hexp j
  set Z : ℝ := ∑ j ∈ s, Real.exp (w j + t * v j) with hZ_def
  have hZ : Z ≠ 0 := (sum_exp_pos hs _).ne'
  have hdiv := (hexp i).fun_div hsum hZ
  have hfun :
      (fun τ ↦ Real.exp (w i + τ * v i) / ∑ j ∈ s, Real.exp (w j + τ * v j)) =
        fun τ ↦ s.softmax (fun j ↦ w j + τ * v j) i := by
    ext τ
    exact (s.softmax_apply (fun j ↦ w j + τ * v j) i).symm
  rw [hfun] at hdiv
  convert hdiv using 1
  simp only [softmax_apply, ← hZ_def]
  have hsum_div :
      (∑ j ∈ s, Real.exp (w j + t * v j) / Z * v j) =
        (∑ j ∈ s, Real.exp (w j + t * v j) * v j) / Z := by
    rw [sum_div]
    exact sum_congr rfl fun j _ ↦ by rw [div_mul_eq_mul_div]
  rw [hsum_div]
  field_simp [hZ]

/-- Simplex Jacobian contraction inequality: for any simplex weight `p` on `s` and any vector
`v : ι → ℝ`, the Euclidean squared norm of `i ↦ p i * (v i - ∑ j ∈ s, p j * v j)` is bounded
above by `∑ i ∈ s, (v i) ^ 2`. -/
theorem sum_sq_simplexWeight_mul_sub_mean_le {s : Finset ι} {p : ι → ℝ}
    (hp : s.IsSimplexWeightOn p) (v : ι → ℝ) :
    ∑ i ∈ s, (p i * (v i - ∑ j ∈ s, p j * v j)) ^ 2 ≤ ∑ i ∈ s, (v i) ^ 2 := by
  set vbar : ℝ := ∑ j ∈ s, p j * v j
  have hp_le_one {i : ι} (hi : i ∈ s) : p i ≤ 1 := by
    calc
      p i ≤ ∑ j ∈ s, p j := single_le_sum (fun j hj ↦ hp.1 j hj) hi
      _ = 1 := hp.2
  have h1 : ∑ i ∈ s, (p i * (v i - vbar)) ^ 2 ≤ ∑ i ∈ s, p i * (v i - vbar) ^ 2 := by
    refine sum_le_sum fun i hi ↦ ?_
    rw [mul_pow]
    have hp_sq : p i ^ 2 ≤ p i := by nlinarith [hp.1 i hi, hp_le_one hi]
    exact mul_le_mul_of_nonneg_right hp_sq (sq_nonneg _)
  have hvar : ∑ i ∈ s, p i * (v i - vbar) ^ 2 = (∑ i ∈ s, p i * (v i) ^ 2) - vbar ^ 2 := by
    have hexpand :
        ∑ i ∈ s, p i * (v i - vbar) ^ 2 =
          ∑ i ∈ s, (p i * (v i) ^ 2 - 2 * vbar * (p i * v i) + vbar ^ 2 * p i) :=
      sum_congr rfl fun i _ ↦ by ring
    rw [hexpand, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, hp.2]
    change (∑ i ∈ s, p i * (v i) ^ 2) - 2 * vbar * vbar + vbar ^ 2 * 1 =
      (∑ i ∈ s, p i * (v i) ^ 2) - vbar ^ 2
    ring
  have h2 : ∑ i ∈ s, p i * (v i) ^ 2 ≤ ∑ i ∈ s, (v i) ^ 2 :=
    sum_le_sum fun i hi ↦ mul_le_of_le_one_left (sq_nonneg _) (hp_le_one hi)
  linarith [h1, hvar, h2, sq_nonneg vbar]

/-- Gao–Pavel `L²` 1-Lipschitz continuity of `Finset.softmax`: on any nonempty finite set `s`,
`Finset.softmax` is non-expansive in the Euclidean norm on `s`. -/
theorem sqrt_sum_sq_softmax_sub_le {s : Finset ι} (hs : s.Nonempty) (z w : ι → ℝ) :
    Real.sqrt (∑ i ∈ s, (s.softmax z i - s.softmax w i) ^ 2) ≤
      Real.sqrt (∑ i ∈ s, (z i - w i) ^ 2) := by
  let v : ι → ℝ := fun i ↦ z i - w i
  let e : ({i // i ∈ s} → ℝ) ≃L[ℝ] EuclideanSpace ℝ {i // i ∈ s} :=
    (EuclideanSpace.equiv {i // i ∈ s} ℝ).symm
  let g : ℝ → {i // i ∈ s} → ℝ := fun τ i ↦ s.softmax (fun j ↦ w j + τ * v j) i.1
  let g' : ℝ → {i // i ∈ s} → ℝ := fun τ i ↦
    s.softmax (fun j ↦ w j + τ * v j) i.1 *
      (v i.1 - ∑ j ∈ s, s.softmax (fun k ↦ w k + τ * v k) j * v j)
  let F : ℝ → EuclideanSpace ℝ {i // i ∈ s} := fun τ ↦ e (g τ)
  let F' : ℝ → EuclideanSpace ℝ {i // i ∈ s} := fun τ ↦ e (g' τ)
  have hnorm_e (u : {i // i ∈ s} → ℝ) :
      ‖e u‖ = Real.sqrt (∑ i : {i // i ∈ s}, (u i) ^ 2) := by
    rw [EuclideanSpace.norm_eq]
    congr 1
    exact sum_congr rfl fun i _ ↦ by
      simp only [e, EuclideanSpace.equiv, PiLp.continuousLinearEquiv_symm_apply,
        WithLp.ofLp_toLp, Real.norm_eq_abs, sq_abs]
  have hderiv (τ : ℝ) : HasDerivAt F (F' τ) τ := by
    have hg : HasDerivAt g (g' τ) τ :=
      hasDerivAt_pi.mpr fun i ↦ hasDerivAt_softmax_affine hs w v i.1 τ
    exact e.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt τ hg
  have hbound (τ : ℝ) (_ : τ ∈ Set.Icc (0 : ℝ) 1) :
      ‖F' τ‖ ≤ Real.sqrt (∑ i ∈ s, (v i) ^ 2) := by
    rw [hnorm_e (g' τ)]
    refine Real.sqrt_le_sqrt ?_
    have hattach :
        ∑ i : {i // i ∈ s}, (g' τ i) ^ 2 =
          ∑ i ∈ s, (s.softmax (fun j ↦ w j + τ * v j) i *
            (v i - ∑ j ∈ s, s.softmax (fun k ↦ w k + τ * v k) j * v j)) ^ 2 := by
      simpa only [g'] using sum_coe_sort s
        (fun i ↦ (s.softmax (fun j ↦ w j + τ * v j) i *
          (v i - ∑ j ∈ s, s.softmax (fun k ↦ w k + τ * v k) j * v j)) ^ 2)
    rw [hattach]
    exact sum_sq_simplexWeight_mul_sub_mean_le (isSimplexWeightOn_softmax hs _) v
  have hmvt :=
    (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun τ _ ↦ (hderiv τ).hasDerivWithinAt) hbound
      ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
  have h10 : ‖(1 : ℝ) - 0‖ = 1 := by norm_num
  rw [h10, mul_one] at hmvt
  have hdiff : F 1 - F 0 = e (fun i ↦ s.softmax z i.1 - s.softmax w i.1) := by
    rw [show F 1 - F 0 = e (g 1 - g 0) from (map_sub e (g 1) (g 0)).symm]
    congr 1
    ext i
    have hz : (fun j ↦ w j + (1 : ℝ) * v j) = z := by
      ext j
      simp [v]
    have hw : (fun j ↦ w j + (0 : ℝ) * v j) = w := by
      ext j
      simp
    simp only [Pi.sub_apply, g, hz, hw]
  rw [hdiff, hnorm_e] at hmvt
  have hsum_eq :
      ∑ i : {i // i ∈ s}, (s.softmax z i.1 - s.softmax w i.1) ^ 2 =
        ∑ i ∈ s, (s.softmax z i - s.softmax w i) ^ 2 :=
    sum_coe_sort s (fun i ↦ (s.softmax z i - s.softmax w i) ^ 2)
  rwa [hsum_eq] at hmvt

/-- `L²` Lipschitz continuity of `Finset.softminWeights β`: on any nonempty finite set `s` and for
`0 ≤ β`, `s.softminWeights β` is `β`-Lipschitz in the Euclidean norm on `s`. -/
theorem sqrt_sum_sq_softminWeights_sub_le {s : Finset ι} (hs : s.Nonempty) {β : ℝ} (hβ : 0 ≤ β)
    (z w : ι → ℝ) :
    Real.sqrt (∑ i ∈ s, (s.softminWeights β z i - s.softminWeights β w i) ^ 2) ≤
      β * Real.sqrt (∑ i ∈ s, (z i - w i) ^ 2) := by
  have hbase := sqrt_sum_sq_softmax_sub_le hs (fun j ↦ -(β * z j)) (fun j ↦ -(β * w j))
  have hsq :
      ∑ i ∈ s, (-(β * z i) - -(β * w i)) ^ 2 = β ^ 2 * ∑ i ∈ s, (z i - w i) ^ 2 := by
    rw [mul_sum]
    exact sum_congr rfl fun i _ ↦ by ring
  rw [hsq, Real.sqrt_mul (sq_nonneg β), Real.sqrt_sq hβ] at hbase
  exact hbase

private lemma sum_abs_le_sqrt_card_mul_sqrt_sum_sq (s : Finset ι) (u : ι → ℝ) :
    ∑ i ∈ s, |u i| ≤ Real.sqrt s.card * Real.sqrt (∑ i ∈ s, (u i) ^ 2) := by
  have hcs : (∑ i ∈ s, |u i|) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, (u i) ^ 2 := by
    calc
      (∑ i ∈ s, |u i|) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, |u i| ^ 2 :=
        sq_sum_le_card_mul_sum_sq
      _ = (s.card : ℝ) * ∑ i ∈ s, (u i) ^ 2 := by
        congr 1
        exact sum_congr rfl fun i _ ↦ sq_abs (u i)
  calc
    ∑ i ∈ s, |u i| = Real.sqrt ((∑ i ∈ s, |u i|) ^ 2) :=
      (Real.sqrt_sq (sum_nonneg fun i _ ↦ abs_nonneg (u i))).symm
    _ ≤ Real.sqrt ((s.card : ℝ) * ∑ i ∈ s, (u i) ^ 2) := Real.sqrt_le_sqrt hcs
    _ = Real.sqrt s.card * Real.sqrt (∑ i ∈ s, (u i) ^ 2) :=
      Real.sqrt_mul (Nat.cast_nonneg _) _

/-- `L¹` Lipschitz continuity of `Finset.softminWeights β`: on any nonempty finite set `s` and for
`0 ≤ β`, the `L¹` change in softmin weights is bounded by `β * √|s|` times the `L¹` change in
energy. -/
theorem sum_abs_softminWeights_sub_le_l1 {s : Finset ι} (hs : s.Nonempty) {β : ℝ} (hβ : 0 ≤ β)
    (z w : ι → ℝ) :
    ∑ i ∈ s, |s.softminWeights β z i - s.softminWeights β w i| ≤
      β * Real.sqrt s.card * ∑ i ∈ s, |z i - w i| := by
  calc
    ∑ i ∈ s, |s.softminWeights β z i - s.softminWeights β w i|
      ≤ Real.sqrt s.card *
          Real.sqrt (∑ i ∈ s, (s.softminWeights β z i - s.softminWeights β w i) ^ 2) :=
        sum_abs_le_sqrt_card_mul_sqrt_sum_sq s _
    _ ≤ Real.sqrt s.card * (β * Real.sqrt (∑ i ∈ s, (z i - w i) ^ 2)) :=
        mul_le_mul_of_nonneg_left (sqrt_sum_sq_softminWeights_sub_le hs hβ z w) (Real.sqrt_nonneg _)
    _ ≤ Real.sqrt s.card * (β * ∑ i ∈ s, |z i - w i|) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (sqrt_sum_sq_le_sum_abs s fun i ↦ z i - w i) hβ)
          (Real.sqrt_nonneg _)
    _ = β * Real.sqrt s.card * ∑ i ∈ s, |z i - w i| := by ring

/-- `L^∞`-to-`L¹` Lipschitz continuity of `Finset.softminWeights β`: on any nonempty finite set `s`
and for `0 ≤ β`, the `L¹` change in softmin weights is bounded by `β * |s|` times the maximum
pointwise energy change on `s`. -/
theorem sum_abs_softminWeights_sub_le_sup {s : Finset ι} (hs : s.Nonempty) {β : ℝ} (hβ : 0 ≤ β)
    (z w : ι → ℝ) :
    ∑ i ∈ s, |s.softminWeights β z i - s.softminWeights β w i| ≤
      β * (s.card : ℝ) * s.sup' hs (fun i ↦ |z i - w i|) := by
  set M : ℝ := s.sup' hs (fun i ↦ |z i - w i|)
  have hM_nonneg : 0 ≤ M := by
    obtain ⟨i₀, hi₀⟩ := hs
    exact (abs_nonneg _).trans (le_sup' (fun i ↦ |z i - w i|) hi₀)
  have hl2 : Real.sqrt (∑ i ∈ s, (z i - w i) ^ 2) ≤ Real.sqrt s.card * M := by
    have hsq : ∑ i ∈ s, (z i - w i) ^ 2 ≤ (s.card : ℝ) * M ^ 2 := by
      calc
        ∑ i ∈ s, (z i - w i) ^ 2 = ∑ i ∈ s, |z i - w i| ^ 2 :=
          sum_congr rfl fun i _ ↦ (sq_abs _).symm
        _ ≤ ∑ _ ∈ s, M ^ 2 := sum_le_sum fun i hi ↦
            pow_le_pow_left₀ (abs_nonneg _) (le_sup' (fun j ↦ |z j - w j|) hi) 2
        _ = (s.card : ℝ) * M ^ 2 := by rw [sum_const, nsmul_eq_mul]
    calc
      Real.sqrt (∑ i ∈ s, (z i - w i) ^ 2) ≤ Real.sqrt ((s.card : ℝ) * M ^ 2) :=
        Real.sqrt_le_sqrt hsq
      _ = Real.sqrt s.card * Real.sqrt (M ^ 2) := Real.sqrt_mul (Nat.cast_nonneg _) _
      _ = Real.sqrt s.card * M := by rw [Real.sqrt_sq hM_nonneg]
  calc
    ∑ i ∈ s, |s.softminWeights β z i - s.softminWeights β w i|
      ≤ Real.sqrt s.card *
          Real.sqrt (∑ i ∈ s, (s.softminWeights β z i - s.softminWeights β w i) ^ 2) :=
        sum_abs_le_sqrt_card_mul_sqrt_sum_sq s _
    _ ≤ Real.sqrt s.card * (β * Real.sqrt (∑ i ∈ s, (z i - w i) ^ 2)) :=
        mul_le_mul_of_nonneg_left (sqrt_sum_sq_softminWeights_sub_le hs hβ z w) (Real.sqrt_nonneg _)
    _ ≤ Real.sqrt s.card * (β * (Real.sqrt s.card * M)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hl2 hβ) (Real.sqrt_nonneg _)
    _ = β * (Real.sqrt s.card * Real.sqrt s.card) * M := by ring
    _ = β * (s.card : ℝ) * M := by rw [Real.mul_self_sqrt (Nat.cast_nonneg _)]

/-- `Fintype` sup-norm specialization of `L^∞`-to-`L¹` Lipschitz continuity for
`Finset.softminWeights`: on any nonempty `Fintype ι` and for `0 ≤ β`, the `L¹` discrepancy over
`Finset.univ` is bounded by `β * Fintype.card ι * ‖z - w‖`. -/
theorem sum_abs_softminWeights_univ_sub_le_norm [Fintype ι] [Nonempty ι] {β : ℝ} (hβ : 0 ≤ β)
    (z w : ι → ℝ) :
    ∑ i : ι, |Finset.univ.softminWeights β z i - Finset.univ.softminWeights β w i| ≤
      β * (Fintype.card ι : ℝ) * ‖z - w‖ := by
  have hsup :
      (univ : Finset ι).sup' univ_nonempty (fun i ↦ |z i - w i|) ≤ ‖z - w‖ :=
    sup'_le univ_nonempty _ fun i _ ↦ by
      simpa only [Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm (z - w) i
  have hbase := sum_abs_softminWeights_sub_le_sup (s := (univ : Finset ι)) univ_nonempty hβ z w
  rw [card_univ] at hbase
  exact hbase.trans (mul_le_mul_of_nonneg_left hsup (mul_nonneg hβ (Nat.cast_nonneg _)))

end Lipschitz

section Witnesses

/-! ### Concrete `Fin 2` witnesses -/

/-- Unique-minimizer witness on `Fin 2`: for `z = (0, 1)`, `Finset.argminDist` concentrates all
mass on `0` (`(1, 0)`). -/
theorem argminDist_fin2_unique :
    (univ : Finset (Fin 2)).argminDist (fun i ↦ (i : ℝ)) 0 = 1 ∧
      (univ : Finset (Fin 2)).argminDist (fun i ↦ (i : ℝ)) 1 = 0 := by
  have huniq :
      (univ : Finset (Fin 2)).argminDist (fun i ↦ (i : ℝ)) 0 = 1 ∧
        ∀ i : Fin 2, i ≠ 0 → (univ : Finset (Fin 2)).argminDist (fun i ↦ (i : ℝ)) i = 0 := by
    refine argminDist_unique (mem_univ (0 : Fin 2)) fun j _ hj ↦ ?_
    fin_cases j
    · exact absurd rfl hj
    · norm_num
  exact ⟨huniq.1, huniq.2 1 (by decide)⟩

/-- Tied-minimizer witness on `Fin 2`: for constant `z = (0, 0)`, `Finset.argminDist` assigns
uniform mass `(1/2, 1/2)`. -/
theorem argminDist_fin2_tied :
    (univ : Finset (Fin 2)).argminDist (fun _ ↦ (0 : ℝ)) 0 = (2 : ℝ)⁻¹ ∧
      (univ : Finset (Fin 2)).argminDist (fun _ ↦ (0 : ℝ)) 1 = (2 : ℝ)⁻¹ := by
  refine ⟨?_, ?_⟩
  · simpa using argminDist_const (s := (univ : Finset (Fin 2))) univ_nonempty (0 : ℝ) (mem_univ 0)
  · simpa using argminDist_const (s := (univ : Finset (Fin 2))) univ_nonempty (0 : ℝ) (mem_univ 1)

/-- Strict separation witness on `Fin 2`: at `β = 1` and `z = (0, 1)`, `Finset.softminWeights`
differs strictly from `Finset.argminDist` at both coordinates and has strictly positive `L¹`
distance `2 / (1 + Real.exp 1)`. -/
theorem softminWeights_fin2_strict_separation :
    (univ : Finset (Fin 2)).softminWeights 1 (fun i ↦ (i : ℝ)) 0 <
        (univ : Finset (Fin 2)).argminDist (fun i ↦ (i : ℝ)) 0 ∧
      (univ : Finset (Fin 2)).argminDist (fun i ↦ (i : ℝ)) 1 <
        (univ : Finset (Fin 2)).softminWeights 1 (fun i ↦ (i : ℝ)) 1 ∧
      ∑ i : Fin 2,
          |(univ : Finset (Fin 2)).softminWeights 1 (fun j ↦ (j : ℝ)) i -
            (univ : Finset (Fin 2)).argminDist (fun j ↦ (j : ℝ)) i| =
        2 / (1 + Real.exp 1) ∧
      0 < ∑ i : Fin 2,
          |(univ : Finset (Fin 2)).softminWeights 1 (fun j ↦ (j : ℝ)) i -
            (univ : Finset (Fin 2)).argminDist (fun j ↦ (j : ℝ)) i| := by
  set z : Fin 2 → ℝ := fun i ↦ (i : ℝ)
  have harg := argminDist_fin2_unique
  have hsum_exp : ∑ j : Fin 2, Real.exp (-(1 * z j)) = 1 + Real.exp (-1) := by
    rw [Fin.sum_univ_two]
    simp [z]
  have hden_pos : 0 < 1 + Real.exp (-1) := by positivity
  have hs0 : (univ : Finset (Fin 2)).softminWeights 1 z 0 = 1 / (1 + Real.exp (-1)) := by
    rw [softminWeights_apply, hsum_exp]
    simp [z]
  have hs1 :
      (univ : Finset (Fin 2)).softminWeights 1 z 1 = Real.exp (-1) / (1 + Real.exp (-1)) := by
    rw [softminWeights_apply, hsum_exp]
    simp [z]
  have hlt0 :
      (univ : Finset (Fin 2)).softminWeights 1 z 0 < (univ : Finset (Fin 2)).argminDist z 0 := by
    rw [hs0, harg.1, div_lt_one hden_pos]
    linarith [Real.exp_pos (-1 : ℝ)]
  have hlt1 :
      (univ : Finset (Fin 2)).argminDist z 1 < (univ : Finset (Fin 2)).softminWeights 1 z 1 := by
    rw [harg.2, hs1]
    exact div_pos (Real.exp_pos (-1)) hden_pos
  have hl1 :
      ∑ i : Fin 2, |(univ : Finset (Fin 2)).softminWeights 1 z i -
          (univ : Finset (Fin 2)).argminDist z i| =
        2 / (1 + Real.exp 1) := by
    rw [Fin.sum_univ_two, abs_of_neg (sub_neg.mpr hlt0), abs_of_pos (sub_pos.mpr hlt1),
      hs0, hs1, harg.1, harg.2, Real.exp_neg]
    have hexp_pos : 0 < Real.exp 1 := Real.exp_pos 1
    field_simp [hexp_pos.ne']
    ring
  refine ⟨hlt0, hlt1, hl1, ?_⟩
  rw [hl1]
  positivity

end Witnesses

end Finset
