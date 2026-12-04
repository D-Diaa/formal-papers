module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.Normed.Group.Real
public import PaperLib.Optimization.Control.DiscreteLyapunov.Basic
public import PaperLib.Optimization.Control.InvariantSet

import Mathlib.Analysis.Normed.Group.FunctionSeries
import PaperLib.Optimization.Control.DiscreteLyapunov.Stein

/-!
# Disturbance Reachable Sets, Minimal Robustly Positively Invariant Sets, and Outer Approximations

This module develops the set-theoretic and topological foundations of linear tube-based model
predictive control for discrete-time uncertain error dynamics $e_{k+1} = A e_k + w_k$ on finite
real vector spaces `n → ℝ`:

1. **Finite-horizon disturbance reachable sets (`PaperLib.Matrix.disturbanceReachableSet`)**:
   recursive Minkowski sums $F_0 = \{0\}$, $F_{k+1} = F_k + A^k W$; explicit `Finset.range k`
   convolution characterization; dual forward-step decomposition $F_{k+1} = A F_k + W$;
   monotonicity when $0 \in W$; preservation of symmetry, convexity, boundedness, and compactness;
   and inclusion into any robust positive invariant set containing the origin.
2. **Minimal robustly positively invariant sets (`PaperLib.Matrix.minimalRpiSet`)**: infinite
   Minkowski series $F_\infty = \{x \mid \exists w : \mathbb{N} \to \mathbb{R}^n,\,
   (\forall i,\, w_i \in W) \wedge \sum_{i=0}^\infty A^i w_i = x\}$; absolute summability and
   uniform convergence on bounded disturbance sets under `Matrix.IsSchurStable`; unconditional
   robust positive invariance, origin membership, symmetry, and convexity; nonemptiness, compactness
   (via Tychonoff's theorem `isCompact_univ_pi` and `continuousOn_tsum`), closedness, boundedness,
   dense exhaustion $\overline{\bigcup_k F_k} = F_\infty$, and `IsLeast` minimality among nonempty
   closed robust positive invariant sets when `A` is Schur stable.
3. **Raković–Kerrigan–Kouramas–Mayne outer RPI approximations**: if $W$ is convex and
   $A^s W \subseteq \alpha W$ for $\alpha \in [0, 1)$, then $(1 - \alpha)^{-1} F_s$ is robustly
   positively invariant (for $s > 0$, or for all $s \in \mathbb{N}$ when $W$ is bounded with
   $0 \in W$); when $W$ is compact, convex, and contains $0$, $(1 - \alpha)^{-1} F_s$ is a compact,
   closed, convex, bounded outer RPI approximation containing `PaperLib.Matrix.minimalRpiSet A W`;
   plus automatic existence of $(s, \alpha)$ when `A.IsSchurStable`, $W$ is bounded, and
   $W \in \mathcal{N}(0)$.
4. **Concrete witnesses on `Fin 2 → ℝ`**: non-degenerate positive witnesses and hypothesis-sharpness
   counterexamples.

## Main definitions

- `PaperLib.Matrix.disturbanceReachableSet`: recursive finite-horizon disturbance reachable set
  $F_k = \bigoplus_{i=0}^{k-1} A^i W$.
- `PaperLib.Matrix.minimalRpiSet`: infinite-series minimal robustly positively invariant set
  $F_\infty = \bigoplus_{i=0}^\infty A^i W$.

## Main results

- `PaperLib.Matrix.disturbanceReachableSet_def`, `PaperLib.Matrix.disturbanceReachableSet_zero`,
  `PaperLib.Matrix.disturbanceReachableSet_succ`, `PaperLib.Matrix.disturbanceReachableSet_one`,
  `PaperLib.Matrix.mem_disturbanceReachableSet_iff_exists_sum`,
  `PaperLib.Matrix.sum_pow_mulVec_mem_disturbanceReachableSet`,
  `PaperLib.Matrix.disturbanceReachableSet_succ_eq_image_add`,
  `PaperLib.Matrix.disturbanceReachableSet_mono_set`,
  `PaperLib.Matrix.nonempty_disturbanceReachableSet`,
  `PaperLib.Matrix.zero_mem_disturbanceReachableSet`,
  `PaperLib.Matrix.disturbanceReachableSet_subset_succ`,
  `PaperLib.Matrix.disturbanceReachableSet_mono`, `PaperLib.Matrix.neg_disturbanceReachableSet`,
  `PaperLib.Convex.disturbanceReachableSet`,
  `PaperLib.Bornology.IsBounded.disturbanceReachableSet`,
  `PaperLib.IsCompact.disturbanceReachableSet`,
  `PaperLib.Matrix.disturbanceReachableSet_subset_of_zero_mem_isRobustPositiveInvariantSet`.
- `PaperLib.Matrix.minimalRpiSet_def`, `PaperLib.Matrix.mem_minimalRpiSet_iff`,
  `PaperLib.Matrix.minimalRpiSet_mono`,
  `PaperLib.Matrix.IsSchurStable.exists_pow_mulVec_pi_norm_bound`,
  `PaperLib.Matrix.IsSchurStable.summable_pow_mulVec_of_isBounded`,
  `PaperLib.Matrix.IsSchurStable.continuousOn_tsum_pow_mulVec`,
  `PaperLib.Matrix.isRobustPositiveInvariantSet_minimalRpiSet`,
  `PaperLib.Matrix.zero_mem_minimalRpiSet`, `PaperLib.Matrix.nonempty_minimalRpiSet`,
  `PaperLib.Matrix.neg_minimalRpiSet`, `PaperLib.Matrix.convex_minimalRpiSet`,
  `PaperLib.Matrix.isCompact_minimalRpiSet`, `PaperLib.Matrix.isClosed_minimalRpiSet`,
  `PaperLib.Matrix.isBounded_minimalRpiSet`,
  `PaperLib.Matrix.disturbanceReachableSet_subset_minimalRpiSet`,
  `PaperLib.Matrix.IsSchurStable.closure_iUnion_disturbanceReachableSet_eq_minimalRpiSet`,
  `PaperLib.Matrix.minimalRpiSet_subset_of_isClosed_zero_mem_isRobustPositiveInvariantSet`,
  `PaperLib.Matrix.minimalRpiSet_subset_of_isClosed_isRobustPositiveInvariantSet`,
  `PaperLib.Matrix.IsSchurStable.isLeast_minimalRpiSet`.
- `PaperLib.Matrix.isRobustPositiveInvariantSet_smul_disturbanceReachableSet_of_pos`,
  `PaperLib.Matrix.isRobustPositiveInvariantSet_smul_disturbanceReachableSet`,
  `PaperLib.Matrix.isCompact_smul_disturbanceReachableSet`,
  `PaperLib.Matrix.isClosed_smul_disturbanceReachableSet`,
  `PaperLib.Matrix.convex_smul_disturbanceReachableSet`,
  `PaperLib.Matrix.isBounded_smul_disturbanceReachableSet`,
  `PaperLib.Matrix.zero_mem_smul_disturbanceReachableSet`,
  `PaperLib.Matrix.minimalRpiSet_subset_smul_disturbanceReachableSet`,
  `PaperLib.Matrix.rakovic_outer_rpi_approx`,
  `PaperLib.Matrix.IsSchurStable.exists_pow_mulVec_mem_smul`.
- `PaperLib.Matrix.exists_not_summable_pow_mulVec_fin_two`,
  `PaperLib.Matrix.exists_not_disturbanceReachableSet_subset_fin_two`,
  `PaperLib.Matrix.exists_not_isRobustPositiveInvariantSet_smul_zero_fin_two`.

## References

- D. Q. Mayne, M. M. Seron, and S. V. Raković, *Robust model predictive control of constrained
  linear systems with bounded disturbances*, Automatica **41** (2005), 219–224,
  `doi:10.1016/j.automatica.2004.08.019`.
- P. J. Goulart, E. C. Kerrigan, and J. M. Maciejowski, *Optimization over state feedback policies
  for robust control with constraints*, Automatica **42** (2006), 523–533,
  `doi:10.1016/j.automatica.2005.08.023`.
- A. B. Kurzhanski and P. Varaiya, *On Ellipsoidal Techniques for Reachability Analysis. Part I:
  External Approximations*, Optimization Methods and Software **17** (2002), 177–206,
  `doi:10.1080/1055678021000012426`.
- D. Q. Mayne, J. B. Rawlings, C. V. Rao, and P. O. M. Scokaert, *Constrained model predictive
  control: Stability and optimality*, Automatica **36** (2000), 789–814,
  `doi:10.1016/s0005-1098(99)00214-9`.
- F. Borrelli, A. Bemporad, and M. Morari, *Predictive Control for Linear and Hybrid Systems*,
  Cambridge University Press, 2017, `doi:10.1017/9781139061759`.
- R. T. Rockafellar, *Convex Analysis*, Princeton University Press, 1970,
  `doi:10.1515/9781400873173`.
-/

public section

open Filter Matrix
open scoped Pointwise Topology

namespace PaperLib

namespace Matrix

/-! ### Part 1: Finite-Horizon Disturbance Reachable Sets -/

private lemma mulVec_finset_sum {ι n : Type*} [Fintype n] (M : Matrix n n ℝ) (s : Finset ι)
    (v : ι → n → ℝ) :
    M *ᵥ (∑ j ∈ s, v j) = ∑ j ∈ s, M *ᵥ v j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, mulVec_add, ih]

section DisturbanceReachableSet

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Finite-horizon disturbance reachable set** $F_k = \bigoplus_{i=0}^{k-1} A^i W$ for the
discrete-time linear error dynamics $e_{k+1} = A e_k + w_k$, defined recursively by $F_0 = \{0\}$
and $F_{k+1} = F_k + A^k W$. -/
@[expose] def disturbanceReachableSet (A : Matrix n n ℝ) (W : Set (n → ℝ)) : ℕ → Set (n → ℝ)
  | 0 => {0}
  | k + 1 => disturbanceReachableSet A W k + (fun w ↦ (A ^ k) *ᵥ w) '' W

/-- Structural `Nat.rec` characterization of `PaperLib.Matrix.disturbanceReachableSet`. -/
theorem disturbanceReachableSet_def (A : Matrix n n ℝ) (W : Set (n → ℝ)) :
    disturbanceReachableSet A W =
      Nat.rec {0} (fun k S ↦ S + (fun w ↦ (A ^ k) *ᵥ w) '' W) := by
  funext k
  induction k with
  | zero => rfl
  | succ k ih => simp only [disturbanceReachableSet, ih]

@[simp, grind =]
lemma disturbanceReachableSet_zero (A : Matrix n n ℝ) (W : Set (n → ℝ)) :
    disturbanceReachableSet A W 0 = {0} := rfl

@[simp, grind =]
lemma disturbanceReachableSet_succ (A : Matrix n n ℝ) (W : Set (n → ℝ)) (k : ℕ) :
    disturbanceReachableSet A W (k + 1) =
      disturbanceReachableSet A W k + (fun w ↦ (A ^ k) *ᵥ w) '' W := rfl

/-- One-step disturbance reachable set identity `disturbanceReachableSet A W 1 = W`. -/
theorem disturbanceReachableSet_one (A : Matrix n n ℝ) (W : Set (n → ℝ)) :
    disturbanceReachableSet A W 1 = W := by
  simp

/-- Explicit `Finset.range k` Minkowski sum characterization of
`PaperLib.Matrix.disturbanceReachableSet A W k`. -/
theorem mem_disturbanceReachableSet_iff_exists_sum {A : Matrix n n ℝ} {W : Set (n → ℝ)}
    {k : ℕ} {x : n → ℝ} :
    x ∈ disturbanceReachableSet A W k ↔
      ∃ w : ℕ → n → ℝ, (∀ i < k, w i ∈ W) ∧ ∑ i ∈ Finset.range k, (A ^ i) *ᵥ w i = x := by
  induction k generalizing x with
  | zero =>
    simp only [disturbanceReachableSet_zero, Set.mem_singleton_iff, not_lt_zero,
      IsEmpty.forall_iff, implies_true, true_and, Finset.range_zero, Finset.sum_empty]
    exact ⟨fun hx ↦ ⟨0, hx.symm⟩, fun ⟨_, hx⟩ ↦ hx.symm⟩
  | succ k ih =>
    rw [disturbanceReachableSet_succ, Set.mem_add]
    refine ⟨?_, ?_⟩
    · rintro ⟨y, hy, z, ⟨wk, hwk, rfl⟩, rfl⟩
      obtain ⟨w, hw, rfl⟩ := ih.mp hy
      refine ⟨fun i ↦ if i < k then w i else wk, fun i _hi ↦ ?_, ?_⟩
      · by_cases hik : i < k
        · simp [hik, hw i hik]
        · simp [hik, hwk]
      · simp only [Finset.sum_range_succ, lt_irrefl, ↓reduceIte]
        congr 1
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        simp [Finset.mem_range.mp hi]
    · rintro ⟨w, hw, rfl⟩
      rw [Finset.sum_range_succ]
      refine ⟨∑ i ∈ Finset.range k, (A ^ i) *ᵥ w i,
        ih.mpr ⟨w, fun i hi ↦ hw i (Nat.lt_succ_of_lt hi), rfl⟩,
        (A ^ k) *ᵥ w k, ⟨w k, hw k (Nat.lt_succ_self k), rfl⟩, rfl⟩

/-- Any finite sum $\sum_{i=0}^{k-1} A^i w_i$ with $w_i \in W$ for $i < k$ lies in
`disturbanceReachableSet A W k`. -/
theorem sum_pow_mulVec_mem_disturbanceReachableSet {A : Matrix n n ℝ} {W : Set (n → ℝ)}
    {k : ℕ} {w : ℕ → n → ℝ} (hw : ∀ i < k, w i ∈ W) :
    (∑ i ∈ Finset.range k, (A ^ i) *ᵥ w i) ∈ disturbanceReachableSet A W k :=
  mem_disturbanceReachableSet_iff_exists_sum.mpr ⟨w, hw, rfl⟩

/-- **Forward one-step Minkowski recursion**:
`disturbanceReachableSet A W (k + 1) = (fun e ↦ A *ᵥ e) '' disturbanceReachableSet A W k + W`. -/
theorem disturbanceReachableSet_succ_eq_image_add (A : Matrix n n ℝ) (W : Set (n → ℝ))
    (k : ℕ) :
    disturbanceReachableSet A W (k + 1) =
      (fun e ↦ A *ᵥ e) '' disturbanceReachableSet A W k + W := by
  ext x
  rw [mem_disturbanceReachableSet_iff_exists_sum, Set.mem_add]
  refine ⟨?_, ?_⟩
  · rintro ⟨w, hw, rfl⟩
    rw [Finset.sum_range_succ']
    refine ⟨A *ᵥ ∑ i ∈ Finset.range k, (A ^ i) *ᵥ w (i + 1),
      ⟨∑ i ∈ Finset.range k, (A ^ i) *ᵥ w (i + 1),
        mem_disturbanceReachableSet_iff_exists_sum.mpr
          ⟨fun i ↦ w (i + 1), fun i hi ↦ hw (i + 1) (Nat.succ_lt_succ hi), rfl⟩, rfl⟩,
      w 0, hw 0 (Nat.zero_lt_succ k), ?_⟩
    rw [mulVec_finset_sum, pow_zero, one_mulVec]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mulVec_mulVec, ← pow_succ']
  · rintro ⟨_, ⟨y, hy, rfl⟩, w₀, hw₀, rfl⟩
    obtain ⟨w, hw, rfl⟩ := mem_disturbanceReachableSet_iff_exists_sum.mp hy
    refine ⟨fun i ↦ match i with | 0 => w₀ | j + 1 => w j, fun i hi ↦ ?_, ?_⟩
    · cases i with
      | zero => exact hw₀
      | succ j => exact hw j (Nat.lt_of_succ_lt_succ hi)
    · dsimp only
      rw [Finset.sum_range_succ', mulVec_finset_sum, pow_zero, one_mulVec]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [pow_succ', mulVec_mulVec]

/-- Monotonicity of `PaperLib.Matrix.disturbanceReachableSet` with respect to `W`. -/
theorem disturbanceReachableSet_mono_set {A : Matrix n n ℝ} {W₁ W₂ : Set (n → ℝ)}
    (hW : W₁ ⊆ W₂) (k : ℕ) :
    disturbanceReachableSet A W₁ k ⊆ disturbanceReachableSet A W₂ k := by
  induction k with
  | zero => exact Set.Subset.rfl
  | succ k ih => exact Set.add_subset_add ih (Set.image_mono hW)

/-- Nonemptiness of `W` implies nonemptiness of `disturbanceReachableSet A W k` for all `k`. -/
theorem nonempty_disturbanceReachableSet {A : Matrix n n ℝ} {W : Set (n → ℝ)}
    (hW : W.Nonempty) (k : ℕ) :
    (disturbanceReachableSet A W k).Nonempty := by
  induction k with
  | zero => exact ⟨0, rfl⟩
  | succ k ih => exact ih.add (hW.image _)

/-- If `0 ∈ W`, then `0 ∈ disturbanceReachableSet A W k` for every horizon `k`. -/
theorem zero_mem_disturbanceReachableSet {A : Matrix n n ℝ} {W : Set (n → ℝ)}
    (hW : 0 ∈ W) (k : ℕ) :
    0 ∈ disturbanceReachableSet A W k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [disturbanceReachableSet_succ]
    exact ⟨0, ih, 0, ⟨0, hW, mulVec_zero _⟩, add_zero 0⟩

/-- One-step horizon inclusion when `0 ∈ W`:
`disturbanceReachableSet A W k ⊆ disturbanceReachableSet A W (k + 1)`. -/
theorem disturbanceReachableSet_subset_succ {A : Matrix n n ℝ} {W : Set (n → ℝ)}
    (hW : 0 ∈ W) (k : ℕ) :
    disturbanceReachableSet A W k ⊆ disturbanceReachableSet A W (k + 1) := by
  intro x hx
  rw [disturbanceReachableSet_succ]
  exact ⟨x, hx, 0, ⟨0, hW, mulVec_zero _⟩, add_zero x⟩

/-- When `0 ∈ W`, `PaperLib.Matrix.disturbanceReachableSet A W` is monotone in the horizon. -/
theorem disturbanceReachableSet_mono {A : Matrix n n ℝ} {W : Set (n → ℝ)} (hW : 0 ∈ W) :
    Monotone (disturbanceReachableSet A W) :=
  monotone_nat_of_le_succ (disturbanceReachableSet_subset_succ hW)

/-- Origin-symmetric disturbance sets `-W = W` yield origin-symmetric reachable sets. -/
theorem neg_disturbanceReachableSet {A : Matrix n n ℝ} {W : Set (n → ℝ)}
    (hW : -W = W) (k : ℕ) :
    -disturbanceReachableSet A W k = disturbanceReachableSet A W k := by
  have hsub : -disturbanceReachableSet A W k ⊆ disturbanceReachableSet A W k := by
    intro x hx
    obtain ⟨w, hw, hsum⟩ := mem_disturbanceReachableSet_iff_exists_sum.mp (Set.mem_neg.mp hx)
    refine mem_disturbanceReachableSet_iff_exists_sum.mpr
      ⟨fun i ↦ -w i, fun i hi ↦ by rw [← hW]; exact Set.neg_mem_neg.mpr (hw i hi), ?_⟩
    calc (∑ i ∈ Finset.range k, (A ^ i) *ᵥ (-w i))
        = -∑ i ∈ Finset.range k, (A ^ i) *ᵥ w i := by
          simp [mulVec_neg, Finset.sum_neg_distrib]
      _ = x := by rw [hsum, neg_neg]
  exact Set.Subset.antisymm hsub fun x hx ↦
    Set.mem_neg.mpr (hsub (Set.mem_neg.mpr (by simpa using hx)))

/-- Every robust positive invariant set `F` containing `0` contains all finite-horizon disturbance
reachable sets `disturbanceReachableSet A W k`. -/
theorem disturbanceReachableSet_subset_of_zero_mem_isRobustPositiveInvariantSet
    {A : Matrix n n ℝ} {W F : Set (n → ℝ)} (hF0 : 0 ∈ F)
    (hF_rpi : Dynamics.IsRobustPositiveInvariantSet (fun e w ↦ A *ᵥ e + w) Set.univ W F)
    (k : ℕ) :
    disturbanceReachableSet A W k ⊆ F := by
  induction k with
  | zero =>
    rintro x rfl
    exact hF0
  | succ k ih =>
    rw [disturbanceReachableSet_succ_eq_image_add]
    rintro _ ⟨_, ⟨y, hy, rfl⟩, w, hw, rfl⟩
    exact hF_rpi.step_mem (ih hy) hw

end DisturbanceReachableSet

end Matrix

section DisturbanceReachableSetPreservation

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Convexity of `W` is preserved by `PaperLib.Matrix.disturbanceReachableSet A W k` for all `k`. -/
theorem Convex.disturbanceReachableSet {W : Set (n → ℝ)} (hW : Convex ℝ W)
    (A : Matrix n n ℝ) (k : ℕ) :
    Convex ℝ (Matrix.disturbanceReachableSet A W k) := by
  induction k with
  | zero => exact convex_singleton 0
  | succ k ih => exact ih.add (hW.linear_image (Matrix.mulVecLin (A ^ k)))

/-- Compactness of `W` is preserved by `PaperLib.Matrix.disturbanceReachableSet A W k` for all `k`.
-/
theorem IsCompact.disturbanceReachableSet {W : Set (n → ℝ)} (hW : IsCompact W)
    (A : Matrix n n ℝ) (k : ℕ) :
    IsCompact (Matrix.disturbanceReachableSet A W k) := by
  induction k with
  | zero => exact isCompact_singleton
  | succ k ih =>
    have hcont : Continuous (fun w : n → ℝ ↦ (A ^ k) *ᵥ w) :=
      LinearMap.continuous_of_finiteDimensional (Matrix.mulVecLin (A ^ k))
    exact ih.add (hW.image hcont)

/-- Boundedness of `W` is preserved by `PaperLib.Matrix.disturbanceReachableSet A W k` for all `k`.
-/
theorem Bornology.IsBounded.disturbanceReachableSet {W : Set (n → ℝ)}
    (hW : Bornology.IsBounded W) (A : Matrix n n ℝ) (k : ℕ) :
    Bornology.IsBounded (Matrix.disturbanceReachableSet A W k) := by
  have hcl : IsCompact (closure W) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure hW.closure
  exact (IsCompact.disturbanceReachableSet hcl A k).isBounded.subset
    (Matrix.disturbanceReachableSet_mono_set subset_closure k)

end DisturbanceReachableSetPreservation

namespace Matrix

/-! ### Part 2: Minimal Robustly Positively Invariant Set and Schur Summability -/

private lemma pi_norm_le_norm_toLp_two {n : Type*} [Fintype n] (v : n → ℝ) :
    ‖v‖ ≤ ‖WithLp.toLp 2 v‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg (WithLp.toLp 2 v))).mpr fun i ↦
    PiLp.norm_apply_le (WithLp.toLp 2 v) i

private lemma norm_toLp_two_le_sqrt_card_mul_pi_norm {n : Type*} [Fintype n] (v : n → ℝ) :
    ‖WithLp.toLp 2 v‖ ≤ √(Fintype.card n : ℝ) * ‖v‖ := by
  rw [EuclideanSpace.norm_eq]
  have hsum : (∑ i : n, ‖v i‖ ^ 2) ≤ (Fintype.card n : ℝ) * ‖v‖ ^ 2 := by
    calc (∑ i : n, ‖v i‖ ^ 2)
        ≤ ∑ _i : n, ‖v‖ ^ 2 := by
          gcongr with i _
          exact norm_le_pi_norm v i
      _ = (Fintype.card n : ℝ) * ‖v‖ ^ 2 := by simp
  calc √(∑ i : n, ‖v i‖ ^ 2)
      ≤ √((Fintype.card n : ℝ) * ‖v‖ ^ 2) := Real.sqrt_le_sqrt hsum
    _ = √(Fintype.card n : ℝ) * √(‖v‖ ^ 2) := Real.sqrt_mul (Nat.cast_nonneg _) _
    _ = √(Fintype.card n : ℝ) * ‖v‖ := by rw [Real.sqrt_sq (norm_nonneg v)]

section MinimalRpiSet

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Minimal robustly positively invariant (mRPI) set**
$F_\infty = \bigoplus_{i=0}^\infty A^i W$ for the autonomous uncertain system
$e_{k+1} = A e_k + w_k$ under disturbances $w_i \in W$. -/
@[expose] def minimalRpiSet (A : Matrix n n ℝ) (W : Set (n → ℝ)) : Set (n → ℝ) :=
  {x | ∃ w : ℕ → n → ℝ, (∀ i, w i ∈ W) ∧ HasSum (fun i ↦ (A ^ i) *ᵥ w i) x}

/-- Definitional characterization of `PaperLib.Matrix.minimalRpiSet`. -/
theorem minimalRpiSet_def (A : Matrix n n ℝ) (W : Set (n → ℝ)) :
    minimalRpiSet A W =
      {x | ∃ w : ℕ → n → ℝ, (∀ i, w i ∈ W) ∧ HasSum (fun i ↦ (A ^ i) *ᵥ w i) x} := rfl

@[grind =]
lemma mem_minimalRpiSet_iff {A : Matrix n n ℝ} {W : Set (n → ℝ)} {x : n → ℝ} :
    x ∈ minimalRpiSet A W ↔
      ∃ w : ℕ → n → ℝ, (∀ i, w i ∈ W) ∧ HasSum (fun i ↦ (A ^ i) *ᵥ w i) x := Iff.rfl

/-- Monotonicity of `PaperLib.Matrix.minimalRpiSet` with respect to the disturbance set `W`. -/
theorem minimalRpiSet_mono {A : Matrix n n ℝ} {W₁ W₂ : Set (n → ℝ)} (hW : W₁ ⊆ W₂) :
    minimalRpiSet A W₁ ⊆ minimalRpiSet A W₂ :=
  fun _ ⟨w, hw, hsum⟩ ↦ ⟨w, fun i ↦ hW (hw i), hsum⟩

/-- **Supremum-norm exponential contraction** for Schur-stable matrices: if `A.IsSchurStable`,
there exist `C > 0` and `γ ∈ (0, 1)` such that `‖(A ^ k) *ᵥ x‖ ≤ C * γ ^ k * ‖x‖` in the
`Pi` norm on `n → ℝ` for all `k` and `x`. -/
theorem IsSchurStable.exists_pow_mulVec_pi_norm_bound {A : Matrix n n ℝ}
    (hA : A.IsSchurStable) :
    ∃ C > 0, ∃ γ ∈ Set.Ioo (0 : ℝ) 1,
      ∀ (k : ℕ) (x : n → ℝ), ‖(A ^ k) *ᵥ x‖ ≤ C * γ ^ k * ‖x‖ := by
  obtain ⟨M, hM, γ, hγ, hbound⟩ := Matrix.isSchurStable_iff_exists_mulVec_norm_bound.mp hA
  let C : ℝ := M * (√(Fintype.card n : ℝ) + 1)
  have hC : 0 < C := by positivity
  refine ⟨C, hC, γ, hγ, fun k x ↦ ?_⟩
  have hγ0 : 0 ≤ M * γ ^ k := by have := hγ.1; positivity
  calc ‖(A ^ k) *ᵥ x‖
      ≤ ‖WithLp.toLp 2 ((A ^ k) *ᵥ x)‖ := pi_norm_le_norm_toLp_two _
    _ ≤ M * γ ^ k * ‖WithLp.toLp 2 x‖ := hbound k x
    _ ≤ M * γ ^ k * (√(Fintype.card n : ℝ) * ‖x‖) :=
        mul_le_mul_of_nonneg_left (norm_toLp_two_le_sqrt_card_mul_pi_norm x) hγ0
    _ ≤ C * γ ^ k * ‖x‖ := by
        have hx0 : 0 ≤ ‖x‖ := norm_nonneg x
        dsimp [C]
        nlinarith

private lemma IsSchurStable.exists_uniform_summable_bound {A : Matrix n n ℝ}
    (hA : A.IsSchurStable) {W : Set (n → ℝ)} (hW : Bornology.IsBounded W) :
    ∃ u : ℕ → ℝ, Summable u ∧ ∀ (i : ℕ), ∀ y ∈ W, ‖(A ^ i) *ᵥ y‖ ≤ u i := by
  obtain ⟨C, hC, γ, hγ, hpow⟩ := IsSchurStable.exists_pow_mulVec_pi_norm_bound hA
  obtain ⟨R, hR⟩ := hW.subset_closedBall (0 : n → ℝ)
  let R' : ℝ := max R 0
  refine ⟨fun i ↦ (C * R') * γ ^ i,
    (summable_geometric_of_lt_one hγ.1.le hγ.2).mul_left (C * R'), fun i y hy ↦ ?_⟩
  have hy_norm : ‖y‖ ≤ R' := by
    have hyR : ‖y‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hy
    exact hyR.trans (le_max_left R 0)
  have hCγ : 0 ≤ C * γ ^ i := by have := hγ.1; positivity
  calc ‖(A ^ i) *ᵥ y‖
      ≤ C * γ ^ i * ‖y‖ := hpow i y
    _ ≤ C * γ ^ i * R' := mul_le_mul_of_nonneg_left hy_norm hCγ
    _ = (C * R') * γ ^ i := by ring

/-- If `A` is Schur stable and `W` is bounded, every disturbance sequence `w : ℕ → n → ℝ` taking
values in `W` produces an unconditionally summable trajectory series `i ↦ (A ^ i) *ᵥ w i`. -/
theorem IsSchurStable.summable_pow_mulVec_of_isBounded {A : Matrix n n ℝ}
    (hA : A.IsSchurStable) {W : Set (n → ℝ)} (hW : Bornology.IsBounded W)
    {w : ℕ → n → ℝ} (hw : ∀ i, w i ∈ W) :
    Summable (fun i ↦ (A ^ i) *ᵥ w i) := by
  obtain ⟨u, hu, hbound⟩ := IsSchurStable.exists_uniform_summable_bound hA hW
  exact Summable.of_norm_bounded hu fun i ↦ hbound i (w i) (hw i)

/-- If `A` is Schur stable and `W` is bounded, the infinite series map
`w ↦ ∑' i, (A ^ i) *ᵥ w i` is continuous on the product disturbance space
`Set.univ.pi (fun _ : ℕ ↦ W)`. -/
theorem IsSchurStable.continuousOn_tsum_pow_mulVec {A : Matrix n n ℝ}
    (hA : A.IsSchurStable) {W : Set (n → ℝ)} (hW : Bornology.IsBounded W) :
    ContinuousOn (fun w : ℕ → n → ℝ ↦ ∑' i : ℕ, (A ^ i) *ᵥ w i)
      (Set.univ.pi fun _ ↦ W) := by
  obtain ⟨u, hu, hbound⟩ := IsSchurStable.exists_uniform_summable_bound hA hW
  refine continuousOn_tsum (fun i ↦ ?_) hu (fun i w hw ↦ hbound i (w i) (hw i trivial))
  have hlin : Continuous (fun v : n → ℝ ↦ (A ^ i) *ᵥ v) :=
    LinearMap.continuous_of_finiteDimensional (mulVecLin (A ^ i))
  exact (hlin.comp (continuous_apply i)).continuousOn

/-- `PaperLib.Matrix.minimalRpiSet A W` is unconditionally a robust positive invariant set for
`(e, w) ↦ A *ᵥ e + w` on `Set.univ` under `W`. -/
theorem isRobustPositiveInvariantSet_minimalRpiSet (A : Matrix n n ℝ) (W : Set (n → ℝ)) :
    Dynamics.IsRobustPositiveInvariantSet (fun e w ↦ A *ᵥ e + w) Set.univ W
      (minimalRpiSet A W) := by
  rw [Dynamics.isRobustPositiveInvariantSet_iff]
  refine ⟨Set.subset_univ _, fun e he w₀ hw₀ ↦ ?_⟩
  obtain ⟨w, hw, hsum⟩ := he
  let w' : ℕ → n → ℝ := fun i ↦ match i with | 0 => w₀ | j + 1 => w j
  refine ⟨w', fun i ↦ by cases i with | zero => exact hw₀ | succ j => exact hw j, ?_⟩
  have hcont : Continuous (mulVecLin A) := LinearMap.continuous_of_finiteDimensional _
  have hAe : HasSum (fun j : ℕ ↦ (A ^ (j + 1)) *ᵥ w' (j + 1))
      (A *ᵥ e + w₀ - ∑ i ∈ Finset.range 1, (A ^ i) *ᵥ w' i) := by
    have heq_val : A *ᵥ e = A *ᵥ e + w₀ - ∑ i ∈ Finset.range 1, (A ^ i) *ᵥ w' i := by
      simp [w']
    rw [← heq_val]
    refine (hsum.map (mulVecLin A) hcont).congr_fun fun j ↦ ?_
    dsimp [w', mulVecLin_apply]
    rw [pow_succ', mulVec_mulVec]
  exact (hasSum_nat_add_iff' 1).mp hAe

/-- If `0 ∈ W`, then `0 ∈ minimalRpiSet A W`. -/
theorem zero_mem_minimalRpiSet {A : Matrix n n ℝ} {W : Set (n → ℝ)} (hW : 0 ∈ W) :
    0 ∈ minimalRpiSet A W :=
  ⟨fun _ ↦ 0, fun _ ↦ hW, by simp⟩

/-- If `A` is Schur stable and `W` is bounded and nonempty, `minimalRpiSet A W` is nonempty. -/
theorem nonempty_minimalRpiSet {A : Matrix n n ℝ} (hA : A.IsSchurStable) {W : Set (n → ℝ)}
    (hW_bdd : Bornology.IsBounded W) (hW_ne : W.Nonempty) :
    (minimalRpiSet A W).Nonempty := by
  obtain ⟨w₀, hw₀⟩ := hW_ne
  have hsum := IsSchurStable.summable_pow_mulVec_of_isBounded hA hW_bdd
    (w := fun _ ↦ w₀) (fun _ ↦ hw₀)
  exact ⟨_, fun _ ↦ w₀, fun _ ↦ hw₀, hsum.hasSum⟩

/-- Origin-symmetric disturbance sets `-W = W` yield an origin-symmetric `minimalRpiSet A W`. -/
theorem neg_minimalRpiSet {A : Matrix n n ℝ} {W : Set (n → ℝ)} (hW : -W = W) :
    -minimalRpiSet A W = minimalRpiSet A W := by
  have hsub : -minimalRpiSet A W ⊆ minimalRpiSet A W := by
    intro x hx
    obtain ⟨w, hw, hsum⟩ := Set.mem_neg.mp hx
    refine ⟨fun i ↦ -w i, fun i ↦ by rw [← hW]; exact Set.neg_mem_neg.mpr (hw i), ?_⟩
    simpa [mulVec_neg] using hsum.neg
  exact Set.Subset.antisymm hsub fun x hx ↦
    Set.mem_neg.mpr (hsub (Set.mem_neg.mpr (by simpa using hx)))

/-- Convexity of `W` implies convexity of `minimalRpiSet A W`. -/
theorem convex_minimalRpiSet {A : Matrix n n ℝ} {W : Set (n → ℝ)} (hW : Convex ℝ W) :
    Convex ℝ (minimalRpiSet A W) := by
  intro x hx y hy a b ha hb hab
  obtain ⟨wx, hwx, hsumx⟩ := hx
  obtain ⟨wy, hwy, hsumy⟩ := hy
  refine ⟨fun i ↦ a • wx i + b • wy i, fun i ↦ hW (hwx i) (hwy i) ha hb hab, ?_⟩
  refine ((hsumx.const_smul a).add (hsumy.const_smul b)).congr_fun fun i ↦ ?_
  rw [mulVec_add, mulVec_smul, mulVec_smul]

/-- **Compactness of the minimal RPI set**: if `A` is Schur stable and `W` is compact, then
`minimalRpiSet A W` is compact (as the continuous infinite-series image of the Tychonoff product
`Set.univ.pi (fun _ : ℕ ↦ W)`). -/
theorem isCompact_minimalRpiSet {A : Matrix n n ℝ} (hA : A.IsSchurStable) {W : Set (n → ℝ)}
    (hW : IsCompact W) :
    IsCompact (minimalRpiSet A W) := by
  let K : Set (ℕ → n → ℝ) := Set.univ.pi fun _ ↦ W
  have hK : IsCompact K := isCompact_univ_pi fun _ ↦ hW
  let Φ : (ℕ → n → ℝ) → (n → ℝ) := fun w ↦ ∑' i : ℕ, (A ^ i) *ᵥ w i
  have hΦ : ContinuousOn Φ K := IsSchurStable.continuousOn_tsum_pow_mulVec hA hW.isBounded
  have heq : minimalRpiSet A W = Φ '' K := by
    ext x
    refine ⟨fun ⟨w, hw, hsum⟩ ↦ ⟨w, fun i _ ↦ hw i, hsum.tsum_eq⟩, ?_⟩
    rintro ⟨w, hw, rfl⟩
    exact ⟨w, fun i ↦ hw i trivial,
      (IsSchurStable.summable_pow_mulVec_of_isBounded hA hW.isBounded fun i ↦ hw i trivial).hasSum⟩
  rw [heq]
  exact hK.image_of_continuousOn hΦ

/-- If `A` is Schur stable and `W` is compact, then `minimalRpiSet A W` is closed. -/
theorem isClosed_minimalRpiSet {A : Matrix n n ℝ} (hA : A.IsSchurStable) {W : Set (n → ℝ)}
    (hW : IsCompact W) :
    IsClosed (minimalRpiSet A W) :=
  (isCompact_minimalRpiSet hA hW).isClosed

/-- If `A` is Schur stable and `W` is bounded, then `minimalRpiSet A W` is bounded. -/
theorem isBounded_minimalRpiSet {A : Matrix n n ℝ} (hA : A.IsSchurStable) {W : Set (n → ℝ)}
    (hW : Bornology.IsBounded W) :
    Bornology.IsBounded (minimalRpiSet A W) := by
  have hcl_cpt : IsCompact (closure W) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure hW.closure
  exact (isCompact_minimalRpiSet hA hcl_cpt).isBounded.subset (minimalRpiSet_mono subset_closure)

/-- Whenever `0 ∈ W`, every finite-horizon disturbance reachable set
`disturbanceReachableSet A W k` is contained in `minimalRpiSet A W`. -/
theorem disturbanceReachableSet_subset_minimalRpiSet {A : Matrix n n ℝ} {W : Set (n → ℝ)}
    (hW : 0 ∈ W) (k : ℕ) :
    disturbanceReachableSet A W k ⊆ minimalRpiSet A W := by
  intro x hx
  obtain ⟨w₀, hw₀, rfl⟩ := mem_disturbanceReachableSet_iff_exists_sum.mp hx
  let w : ℕ → n → ℝ := fun i ↦ if i < k then w₀ i else 0
  refine ⟨w, fun i ↦ ?_, ?_⟩
  · by_cases hi : i < k
    · simp [w, hi, hw₀ i hi]
    · simp [w, hi, hW]
  · have hfin : HasSum (fun i ↦ (A ^ i) *ᵥ w i) (∑ i ∈ Finset.range k, (A ^ i) *ᵥ w i) :=
      hasSum_sum_of_ne_finset_zero fun i hi ↦ by
        have hik : ¬ i < k := by simpa [Finset.mem_range] using hi
        simp [w, hik]
    have hsum_eq :
        (∑ i ∈ Finset.range k, (A ^ i) *ᵥ w i) = ∑ i ∈ Finset.range k, (A ^ i) *ᵥ w₀ i :=
      Finset.sum_congr rfl fun i hi ↦ by simp [w, Finset.mem_range.mp hi]
    rwa [hsum_eq] at hfin

/-- **Exhaustion identity** $\overline{\bigcup_{k \ge 0} F_k} = F_\infty$: when `A` is Schur
stable and `W` is compact with `0 ∈ W`, `minimalRpiSet A W` is the closure of the union of all
finite-horizon disturbance reachable sets. -/
theorem IsSchurStable.closure_iUnion_disturbanceReachableSet_eq_minimalRpiSet
    {A : Matrix n n ℝ} (hA : A.IsSchurStable) {W : Set (n → ℝ)} (hW : IsCompact W)
    (hW0 : 0 ∈ W) :
    closure (⋃ k : ℕ, disturbanceReachableSet A W k) = minimalRpiSet A W := by
  refine Set.Subset.antisymm ?_ fun x ⟨w, hw, hsum⟩ ↦ ?_
  · exact closure_minimal
      (Set.iUnion_subset fun k ↦ disturbanceReachableSet_subset_minimalRpiSet hW0 k)
      (isClosed_minimalRpiSet hA hW)
  · refine mem_closure_of_tendsto hsum.tendsto_sum_nat (Eventually.of_forall fun k ↦ ?_)
    exact Set.mem_iUnion.mpr
      ⟨k, sum_pow_mulVec_mem_disturbanceReachableSet fun i _ ↦ hw i⟩

/-- Any closed robust positive invariant set `F` containing `0` contains `minimalRpiSet A W`. -/
theorem minimalRpiSet_subset_of_isClosed_zero_mem_isRobustPositiveInvariantSet
    {A : Matrix n n ℝ} {W F : Set (n → ℝ)} (hF_cl : IsClosed F) (hF0 : 0 ∈ F)
    (hF_rpi : Dynamics.IsRobustPositiveInvariantSet (fun e w ↦ A *ᵥ e + w) Set.univ W F) :
    minimalRpiSet A W ⊆ F := by
  intro x ⟨w, hw, hsum⟩
  refine hF_cl.mem_of_tendsto hsum.tendsto_sum_nat (Eventually.of_forall fun k ↦ ?_)
  exact disturbanceReachableSet_subset_of_zero_mem_isRobustPositiveInvariantSet hF0 hF_rpi k
    (sum_pow_mulVec_mem_disturbanceReachableSet fun i _ ↦ hw i)

/-- **Minimality of `PaperLib.Matrix.minimalRpiSet`**: if `A` is Schur stable, every nonempty closed
robustly positively invariant set `F` for `(e, w) ↦ A *ᵥ e + w` under `W` satisfies
`minimalRpiSet A W ⊆ F`. -/
theorem minimalRpiSet_subset_of_isClosed_isRobustPositiveInvariantSet
    {A : Matrix n n ℝ} (hA : A.IsSchurStable) {W F : Set (n → ℝ)}
    (hF_cl : IsClosed F) (hF_ne : F.Nonempty)
    (hF_rpi : Dynamics.IsRobustPositiveInvariantSet (fun e w ↦ A *ᵥ e + w) Set.univ W F) :
    minimalRpiSet A W ⊆ F := by
  obtain ⟨e₀, he₀⟩ := hF_ne
  have hstep : ∀ (k : ℕ) (w : ℕ → n → ℝ), (∀ i, w i ∈ W) →
      (A ^ k) *ᵥ e₀ + ∑ i ∈ Finset.range k, (A ^ i) *ᵥ w i ∈ F := by
    intro k
    induction k with
    | zero =>
      intro _ _
      simpa using he₀
    | succ k ih =>
      intro w hw
      have hprev : (A ^ k) *ᵥ e₀ + ∑ i ∈ Finset.range k, (A ^ i) *ᵥ w (i + 1) ∈ F :=
        ih (fun i ↦ w (i + 1)) (fun i ↦ hw (i + 1))
      have hnext := hF_rpi.step_mem hprev (hw 0)
      have heq :
          A *ᵥ ((A ^ k) *ᵥ e₀ + ∑ i ∈ Finset.range k, (A ^ i) *ᵥ w (i + 1)) + w 0 =
            (A ^ (k + 1)) *ᵥ e₀ + ∑ i ∈ Finset.range (k + 1), (A ^ i) *ᵥ w i := by
        rw [mulVec_add, mulVec_mulVec, ← pow_succ', mulVec_finset_sum, Finset.sum_range_succ',
          pow_zero, one_mulVec, add_assoc]
        congr 2
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [mulVec_mulVec, ← pow_succ']
      rwa [heq] at hnext
  have he₀_zero : Tendsto (fun k : ℕ ↦ (A ^ k) *ᵥ e₀) atTop (𝓝 0) := by
    have hcont : Continuous (fun M : Matrix n n ℝ ↦ M *ᵥ e₀) := by fun_prop
    have hlim0 := (hcont.tendsto (0 : Matrix n n ℝ)).comp (Matrix.isSchurStable_iff.mp hA)
    rwa [zero_mulVec] at hlim0
  intro x ⟨w, hw, hsum⟩
  have hlim : Tendsto (fun k : ℕ ↦ (A ^ k) *ᵥ e₀ + ∑ i ∈ Finset.range k, (A ^ i) *ᵥ w i)
      atTop (𝓝 x) := by
    simpa using he₀_zero.add hsum.tendsto_sum_nat
  exact hF_cl.mem_of_tendsto hlim (Eventually.of_forall fun k ↦ hstep k w hw)

/-- **Order-theoretic minimality (`IsLeast`)**: when `A` is Schur stable and `W` is compact and
nonempty, `minimalRpiSet A W` is the least element (under `⊆`) of the family of nonempty closed
robustly positively invariant sets for `(e, w) ↦ A *ᵥ e + w` under `W`. -/
theorem IsSchurStable.isLeast_minimalRpiSet {A : Matrix n n ℝ} (hA : A.IsSchurStable)
    {W : Set (n → ℝ)} (hW : IsCompact W) (hW_ne : W.Nonempty) :
    IsLeast
      {F : Set (n → ℝ) | IsClosed F ∧ F.Nonempty ∧
        Dynamics.IsRobustPositiveInvariantSet (fun e w ↦ A *ᵥ e + w) Set.univ W F}
      (minimalRpiSet A W) :=
  ⟨⟨isClosed_minimalRpiSet hA hW, nonempty_minimalRpiSet hA hW.isBounded hW_ne,
    isRobustPositiveInvariantSet_minimalRpiSet A W⟩,
    fun _ ⟨hF_cl, hF_ne, hF_rpi⟩ ↦
      minimalRpiSet_subset_of_isClosed_isRobustPositiveInvariantSet hA hF_cl hF_ne hF_rpi⟩

end MinimalRpiSet

/-! ### Part 3: Raković–Kerrigan–Kouramas–Mayne Outer RPI Approximations -/

private lemma eq_singleton_zero_of_isBounded_subset_smul {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {W : Set E}
    (hW_bdd : Bornology.IsBounded W) (hW0 : 0 ∈ W) {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1)
    (hsub : ∀ w ∈ W, w ∈ α • W) :
    W = {0} := by
  refine Set.Subset.antisymm (fun w hw ↦ ?_) (Set.singleton_subset_iff.mpr hW0)
  obtain ⟨R, hR⟩ := hW_bdd.subset_closedBall (0 : E)
  let R' : ℝ := max R 0
  have hpow_mem : ∀ m : ℕ, w ∈ (α ^ m) • W := by
    intro m
    induction m with
    | zero => simpa using hw
    | succ m ih =>
      rcases Set.mem_smul_set.mp ih with ⟨u, hu, rfl⟩
      rcases Set.mem_smul_set.mp (hsub u hu) with ⟨v, hv, rfl⟩
      exact Set.mem_smul_set.mpr ⟨v, hv, by rw [smul_smul, pow_succ]⟩
  have hnorm_le : ∀ m : ℕ, ‖w‖ ≤ R' * α ^ m := fun m ↦ by
    rcases Set.mem_smul_set.mp (hpow_mem m) with ⟨v, hv, rfl⟩
    have hvR : ‖v‖ ≤ R' :=
      (by simpa [Metric.mem_closedBall, dist_zero_right] using hR hv : ‖v‖ ≤ R).trans
        (le_max_left R 0)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hα.1 m), mul_comm]
    exact mul_le_mul_of_nonneg_right hvR (pow_nonneg hα.1 m)
  have hlim : Tendsto (fun m : ℕ ↦ R' * α ^ m) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hα.1 hα.2).const_mul R'
  have hle0 : ‖w‖ ≤ 0 := ge_of_tendsto' hlim hnorm_le
  exact Set.mem_singleton_iff.mpr (norm_le_zero_iff.mp hle0)

section RakovicOuterRpi

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Raković–Kerrigan–Kouramas–Mayne outer RPI theorem (positive horizon `0 < s`)**: if `W` is
convex, `α ∈ [0, 1)`, `0 < s`, and `∀ w ∈ W, (A ^ s) *ᵥ w ∈ α • W`, then
`(1 - α)⁻¹ • disturbanceReachableSet A W s` is robustly positively invariant for
`(e, w) ↦ A *ᵥ e + w` under `W`. -/
theorem isRobustPositiveInvariantSet_smul_disturbanceReachableSet_of_pos
    {A : Matrix n n ℝ} {W : Set (n → ℝ)} (hW_conv : Convex ℝ W)
    {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) {s : ℕ} (hs_pos : 0 < s)
    (hs : ∀ w ∈ W, (A ^ s) *ᵥ w ∈ α • W) :
    Dynamics.IsRobustPositiveInvariantSet (fun e w ↦ A *ᵥ e + w) Set.univ W
      ((1 - α)⁻¹ • disturbanceReachableSet A W s) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hs_pos.ne'
  have h1α : 0 < 1 - α := sub_pos.mpr hα.2
  rw [Dynamics.isRobustPositiveInvariantSet_iff]
  refine ⟨Set.subset_univ _, fun e he w₀ hw₀ ↦ ?_⟩
  rcases he with ⟨y, hy, rfl⟩
  obtain ⟨u, hu, rfl⟩ := mem_disturbanceReachableSet_iff_exists_sum.mp hy
  obtain ⟨v, hv, hAv⟩ := Set.mem_smul_set.mp (hs (u m) (hu m (Nat.lt_succ_self m)))
  have hw' : α • v + (1 - α) • w₀ ∈ W :=
    hW_conv hv hw₀ hα.1 h1α.le (by ring)
  let u' : ℕ → n → ℝ := fun j ↦ match j with | 0 => α • v + (1 - α) • w₀ | i + 1 => u i
  have hu'_mem : ∀ j < m + 1, u' j ∈ W := fun j hj ↦ by
    cases j with
    | zero => exact hw'
    | succ i => exact hu i (by omega)
  refine Set.mem_smul_set.mpr ⟨∑ j ∈ Finset.range (m + 1), (A ^ j) *ᵥ u' j,
    sum_pow_mulVec_mem_disturbanceReachableSet hu'_mem, ?_⟩
  have hsum_eq :
      (∑ j ∈ Finset.range (m + 1), (A ^ j) *ᵥ u' j) =
        A *ᵥ (∑ i ∈ Finset.range (m + 1), (A ^ i) *ᵥ u i) + (1 - α) • w₀ := by
    calc (∑ j ∈ Finset.range (m + 1), (A ^ j) *ᵥ u' j)
        = (∑ i ∈ Finset.range m, (A ^ (i + 1)) *ᵥ u i) + (α • v + (1 - α) • w₀) := by
          rw [Finset.sum_range_succ']
          simp [u']
      _ = (∑ i ∈ Finset.range m, A *ᵥ ((A ^ i) *ᵥ u i)) + A *ᵥ ((A ^ m) *ᵥ u m) +
            (1 - α) • w₀ := by
          have htail : (∑ i ∈ Finset.range m, (A ^ (i + 1)) *ᵥ u i) =
              ∑ i ∈ Finset.range m, A *ᵥ ((A ^ i) *ᵥ u i) :=
            Finset.sum_congr rfl fun i _ ↦ by rw [pow_succ', mulVec_mulVec]
          have htop : α • v = A *ᵥ ((A ^ m) *ᵥ u m) := by
            rw [hAv, pow_succ', mulVec_mulVec]
          rw [htail, htop]
          abel
      _ = A *ᵥ (∑ i ∈ Finset.range (m + 1), (A ^ i) *ᵥ u i) + (1 - α) • w₀ := by
          rw [Finset.sum_range_succ, mulVec_add, mulVec_finset_sum]
  rw [hsum_eq, smul_add, smul_smul, inv_mul_cancel₀ h1α.ne', one_smul, mulVec_smul]

/-- **Raković–Kerrigan–Kouramas–Mayne outer RPI theorem (all `s : ℕ` on bounded `W`)**: if `W`
is convex, bounded, and contains `0`, `α ∈ [0, 1)`, and `∀ w ∈ W, (A ^ s) *ᵥ w ∈ α • W`, then
`(1 - α)⁻¹ • disturbanceReachableSet A W s` is robustly positively invariant for
`(e, w) ↦ A *ᵥ e + w` under `W`. -/
theorem isRobustPositiveInvariantSet_smul_disturbanceReachableSet
    {A : Matrix n n ℝ} {W : Set (n → ℝ)} (hW_conv : Convex ℝ W)
    (hW_bdd : Bornology.IsBounded W) (hW0 : 0 ∈ W) {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1)
    {s : ℕ} (hs : ∀ w ∈ W, (A ^ s) *ᵥ w ∈ α • W) :
    Dynamics.IsRobustPositiveInvariantSet (fun e w ↦ A *ᵥ e + w) Set.univ W
      ((1 - α)⁻¹ • disturbanceReachableSet A W s) := by
  rcases Nat.eq_zero_or_pos s with rfl | hs_pos
  · have hW_zero : W = {0} :=
      eq_singleton_zero_of_isBounded_subset_smul hW_bdd hW0 hα (by simpa using hs)
    rw [hW_zero, disturbanceReachableSet_zero, Set.smul_set_singleton, smul_zero,
      Dynamics.isRobustPositiveInvariantSet_iff]
    refine ⟨Set.subset_univ _, ?_⟩
    rintro _ rfl _ rfl
    simp
  · exact isRobustPositiveInvariantSet_smul_disturbanceReachableSet_of_pos hW_conv hα hs_pos hs

/-- Convexity of the Raković outer RPI approximation `(1 - α)⁻¹ • disturbanceReachableSet A W s`. -/
theorem convex_smul_disturbanceReachableSet {W : Set (n → ℝ)} (hW : Convex ℝ W)
    (A : Matrix n n ℝ) (α : ℝ) (s : ℕ) :
    Convex ℝ ((1 - α)⁻¹ • disturbanceReachableSet A W s) :=
  (Convex.disturbanceReachableSet hW A s).smul (1 - α)⁻¹

/-- Boundedness of the Raković outer RPI approximation `(1 - α)⁻¹ • disturbanceReachableSet A W s`
when `W` is bounded. -/
theorem isBounded_smul_disturbanceReachableSet {W : Set (n → ℝ)} (hW : Bornology.IsBounded W)
    (A : Matrix n n ℝ) (α : ℝ) (s : ℕ) :
    Bornology.IsBounded ((1 - α)⁻¹ • disturbanceReachableSet A W s) :=
  (Bornology.IsBounded.disturbanceReachableSet hW A s).smul₀ (1 - α)⁻¹

/-- Compactness of the Raković outer RPI approximation `(1 - α)⁻¹ • disturbanceReachableSet A W s`
when `W` is compact. -/
theorem isCompact_smul_disturbanceReachableSet {W : Set (n → ℝ)} (hW : IsCompact W)
    (A : Matrix n n ℝ) (α : ℝ) (s : ℕ) :
    IsCompact ((1 - α)⁻¹ • disturbanceReachableSet A W s) :=
  (IsCompact.disturbanceReachableSet hW A s).smul (1 - α)⁻¹

/-- Closedness of the Raković outer RPI approximation `(1 - α)⁻¹ • disturbanceReachableSet A W s`
when `W` is compact. -/
theorem isClosed_smul_disturbanceReachableSet {W : Set (n → ℝ)} (hW : IsCompact W)
    (A : Matrix n n ℝ) (α : ℝ) (s : ℕ) :
    IsClosed ((1 - α)⁻¹ • disturbanceReachableSet A W s) :=
  (isCompact_smul_disturbanceReachableSet hW A α s).isClosed

/-- Origin membership `0 ∈ (1 - α)⁻¹ • disturbanceReachableSet A W s` when `0 ∈ W`. -/
theorem zero_mem_smul_disturbanceReachableSet {A : Matrix n n ℝ} {W : Set (n → ℝ)}
    (hW0 : 0 ∈ W) (α : ℝ) (s : ℕ) :
    0 ∈ (1 - α)⁻¹ • disturbanceReachableSet A W s :=
  ⟨0, zero_mem_disturbanceReachableSet hW0 s, smul_zero _⟩

/-- **Outer approximation of `PaperLib.Matrix.minimalRpiSet`**: if `W` is compact and convex with
`0 ∈ W`, `α ∈ [0, 1)`, and `∀ w ∈ W, (A ^ s) *ᵥ w ∈ α • W`, then
`minimalRpiSet A W ⊆ (1 - α)⁻¹ • disturbanceReachableSet A W s`. -/
theorem minimalRpiSet_subset_smul_disturbanceReachableSet {A : Matrix n n ℝ} {W : Set (n → ℝ)}
    (hW_conv : Convex ℝ W) (hW_cpt : IsCompact W) (hW0 : 0 ∈ W)
    {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) {s : ℕ}
    (hs : ∀ w ∈ W, (A ^ s) *ᵥ w ∈ α • W) :
    minimalRpiSet A W ⊆ (1 - α)⁻¹ • disturbanceReachableSet A W s :=
  minimalRpiSet_subset_of_isClosed_zero_mem_isRobustPositiveInvariantSet
    (isClosed_smul_disturbanceReachableSet hW_cpt A α s)
    (zero_mem_smul_disturbanceReachableSet hW0 α s)
    (isRobustPositiveInvariantSet_smul_disturbanceReachableSet hW_conv hW_cpt.isBounded hW0 hα hs)

/-- **Raković–Kerrigan–Kouramas–Mayne outer RPI approximation theorem**: if `W` is convex, closed,
and bounded (equivalently compact in `n → ℝ`) with `0 ∈ W`, `α ∈ [0, 1)`, and
`∀ w ∈ W, (A ^ s) *ᵥ w ∈ α • W`, then `(1 - α)⁻¹ • disturbanceReachableSet A W s` is robustly
positively invariant, closed, convex, bounded, contains `0`, and contains `minimalRpiSet A W`. -/
theorem rakovic_outer_rpi_approx {A : Matrix n n ℝ} {W : Set (n → ℝ)}
    (hW_conv : Convex ℝ W) (hW_cl : IsClosed W) (hW_bdd : Bornology.IsBounded W)
    (hW0 : 0 ∈ W) {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) {s : ℕ}
    (hs : ∀ w ∈ W, (A ^ s) *ᵥ w ∈ α • W) :
    Dynamics.IsRobustPositiveInvariantSet (fun e w ↦ A *ᵥ e + w) Set.univ W
        ((1 - α)⁻¹ • disturbanceReachableSet A W s) ∧
      IsClosed ((1 - α)⁻¹ • disturbanceReachableSet A W s) ∧
      Convex ℝ ((1 - α)⁻¹ • disturbanceReachableSet A W s) ∧
      Bornology.IsBounded ((1 - α)⁻¹ • disturbanceReachableSet A W s) ∧
      0 ∈ (1 - α)⁻¹ • disturbanceReachableSet A W s ∧
      minimalRpiSet A W ⊆ (1 - α)⁻¹ • disturbanceReachableSet A W s := by
  have hW_cpt : IsCompact W := Metric.isCompact_of_isClosed_isBounded hW_cl hW_bdd
  exact ⟨isRobustPositiveInvariantSet_smul_disturbanceReachableSet hW_conv hW_bdd hW0 hα hs,
    isClosed_smul_disturbanceReachableSet hW_cpt A α s,
    convex_smul_disturbanceReachableSet hW_conv A α s,
    isBounded_smul_disturbanceReachableSet hW_bdd A α s,
    zero_mem_smul_disturbanceReachableSet hW0 α s,
    minimalRpiSet_subset_smul_disturbanceReachableSet hW_conv hW_cpt hW0 hα hs⟩

/-- **Existence of a Raković contraction horizon**: if `A` is Schur stable, `W` is bounded, and
`W ∈ 𝓝 0`, then for every `α ∈ (0, 1)` there exists `s > 0` such that
`∀ w ∈ W, (A ^ s) *ᵥ w ∈ α • W`. -/
theorem IsSchurStable.exists_pow_mulVec_mem_smul {A : Matrix n n ℝ} (hA : A.IsSchurStable)
    {W : Set (n → ℝ)} (hW_bdd : Bornology.IsBounded W) (hW_nhds : W ∈ 𝓝 0)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ s : ℕ, 0 < s ∧ ∀ w ∈ W, (A ^ s) *ᵥ w ∈ α • W := by
  obtain ⟨r, hr_pos, hrW⟩ := Metric.mem_nhds_iff.mp hW_nhds
  obtain ⟨R, hRW⟩ := hW_bdd.subset_closedBall (0 : n → ℝ)
  let R' : ℝ := max R 1
  obtain ⟨C, hC_pos, γ, hγ, hpow⟩ := IsSchurStable.exists_pow_mulVec_pi_norm_bound hA
  have hlim : Tendsto (fun s : ℕ ↦ C * R' * γ ^ s) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hγ.1.le hγ.2).const_mul (C * R')
  have hαr_pos : 0 < α * r := mul_pos hα.1 hr_pos
  have hev : ∀ᶠ s : ℕ in atTop, C * R' * γ ^ s < α * r :=
    hlim.eventually (gt_mem_nhds hαr_pos)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  refine ⟨N + 1, Nat.succ_pos N, fun w hw ↦ ?_⟩
  have hw_norm : ‖w‖ ≤ R' :=
    (by simpa [Metric.mem_closedBall, dist_zero_right] using hRW hw : ‖w‖ ≤ R).trans
      (le_max_left R 1)
  have hAw_lt : ‖(A ^ (N + 1)) *ᵥ w‖ < α * r := by
    have hCγ : 0 ≤ C * γ ^ (N + 1) := by have := hγ.1; positivity
    calc ‖(A ^ (N + 1)) *ᵥ w‖
        ≤ C * γ ^ (N + 1) * ‖w‖ := hpow (N + 1) w
      _ ≤ C * γ ^ (N + 1) * R' := mul_le_mul_of_nonneg_left hw_norm hCγ
      _ = C * R' * γ ^ (N + 1) := by ring
      _ < α * r := hN (N + 1) (Nat.le_succ N)
  have hmem_ball : α⁻¹ • ((A ^ (N + 1)) *ᵥ w) ∈ Metric.ball (0 : n → ℝ) r := by
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hα.1)]
    exact (inv_mul_lt_iff₀ hα.1).mpr hAw_lt
  exact Set.mem_smul_set.mpr ⟨α⁻¹ • ((A ^ (N + 1)) *ᵥ w), hrW hmem_ball,
    smul_inv_smul₀ hα.1.ne' _⟩

end RakovicOuterRpi

/-! ### Part 4: Nontrivial Positive and Sharpness Witnesses on `Fin 2 → ℝ` -/

section FinTwoWitnesses

/-- **Nontrivial positive witness on `Fin 2 → ℝ`**: for $A = \frac{1}{2} I_2$ and the unit
$\ell_\infty$ closed ball $W = \overline{B}(0, 1)$, `A` is Schur stable, `minimalRpiSet A W` is
nontrivial (contains both `0` and `fun _ ↦ 2`) and compact, and the Raković outer RPI
approximation at `s = 1`, `α = 1 / 2` is robustly positively invariant and contains
`minimalRpiSet A W`. -/
private theorem exists_minimalRpiSet_rakovic_witness_fin_two :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (W : Set (Fin 2 → ℝ)),
      A.IsSchurStable ∧
      IsCompact W ∧ Convex ℝ W ∧ 0 ∈ W ∧
      (minimalRpiSet A W).Nontrivial ∧
      (∀ w ∈ W, (A ^ 1) *ᵥ w ∈ (1 / 2 : ℝ) • W) ∧
      Dynamics.IsRobustPositiveInvariantSet (fun e w ↦ A *ᵥ e + w) Set.univ W
        ((1 - (1 / 2 : ℝ))⁻¹ • disturbanceReachableSet A W 1) ∧
      minimalRpiSet A W ⊆ (1 - (1 / 2 : ℝ))⁻¹ • disturbanceReachableSet A W 1 := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • 1
  let W : Set (Fin 2 → ℝ) := Metric.closedBall 0 1
  have hA : A.IsSchurStable := Matrix.isSchurStable_smul_one (by norm_num)
  have hW_cpt : IsCompact W := isCompact_closedBall 0 1
  have hW_conv : Convex ℝ W := convex_closedBall 0 1
  have hW0 : (0 : Fin 2 → ℝ) ∈ W := Metric.mem_closedBall_self zero_le_one
  have hs : ∀ w ∈ W, (A ^ 1) *ᵥ w ∈ (1 / 2 : ℝ) • W := fun w hw ↦
    Set.mem_smul_set.mpr ⟨w, hw, by ext i; fin_cases i <;> simp [A, mulVec, Matrix.one_apply]⟩
  have hα : (1 / 2 : ℝ) ∈ Set.Ico (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h1_mem : (fun _ : Fin 2 ↦ (1 : ℝ)) ∈ W := by
    rw [Metric.mem_closedBall, dist_zero_right]
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ ↦ ?_
    norm_num
  have h2_mem : (fun _ : Fin 2 ↦ (2 : ℝ)) ∈ minimalRpiSet A W := by
    refine ⟨fun _ ↦ fun _ ↦ 1, fun _ ↦ h1_mem, ?_⟩
    have hgeom : HasSum (fun i : ℕ ↦ ((1 / 2 : ℝ) ^ i)) 2 := by
      convert hasSum_geometric_of_lt_one
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) using 1
      norm_num
    refine Pi.hasSum.mpr fun j ↦ hgeom.congr_fun fun i ↦ ?_
    fin_cases j <;> simp [A, smul_pow, mulVec, Matrix.one_apply]
  have hnontriv : (minimalRpiSet A W).Nontrivial := by
    refine ⟨0, zero_mem_minimalRpiSet hW0, fun _ ↦ 2, h2_mem, fun h02 ↦ ?_⟩
    have h0 := congr_fun h02 0
    norm_num at h0
  exact ⟨A, W, hA, hW_cpt, hW_conv, hW0, hnontriv, hs,
    isRobustPositiveInvariantSet_smul_disturbanceReachableSet hW_conv hW_cpt.isBounded hW0 hα hs,
    minimalRpiSet_subset_smul_disturbanceReachableSet hW_conv hW_cpt hW0 hα hs⟩

/-- **Sharpness of `Matrix.IsSchurStable` on `Fin 2 → ℝ`**: for the unstable matrix $A = 2 I_2$
and compact convex $W = \overline{B}(0, 1)$, there exists a bounded disturbance sequence in `W`
whose trajectory series `i ↦ (A ^ i) *ᵥ w i` is not summable. -/
theorem exists_not_summable_pow_mulVec_fin_two :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (W : Set (Fin 2 → ℝ)) (w : ℕ → Fin 2 → ℝ),
      ¬ A.IsSchurStable ∧ IsCompact W ∧ (∀ i, w i ∈ W) ∧
      ¬ Summable (fun i ↦ (A ^ i) *ᵥ w i) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := (2 : ℝ) • 1
  let W : Set (Fin 2 → ℝ) := Metric.closedBall 0 1
  let w : ℕ → Fin 2 → ℝ := fun _ _ ↦ 1
  have hw : ∀ i, w i ∈ W := fun _ ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ ↦ by norm_num
  have hnot_sum : ¬ Summable (fun i ↦ (A ^ i) *ᵥ w i) := by
    intro hsum
    have h0 : Summable (fun i : ℕ ↦ ((A ^ i) *ᵥ w i) 0) :=
      (Pi.summable.mp hsum) 0
    have hpow2 : ∀ i : ℕ, ((A ^ i) *ᵥ w i) 0 = (2 : ℝ) ^ i := fun i ↦ by
      simp [A, w, smul_pow, mulVec, Matrix.one_apply]
    have hlim := (h0.congr hpow2).tendsto_atTop_zero
    have hge1 : ∀ i : ℕ, (1 : ℝ) ≤ (2 : ℝ) ^ i := fun i ↦ one_le_pow₀ (by norm_num)
    have h10 : (1 : ℝ) ≤ 0 := ge_of_tendsto' hlim hge1
    linarith
  have hnot_schur : ¬ A.IsSchurStable := fun hA ↦
    hnot_sum (IsSchurStable.summable_pow_mulVec_of_isBounded hA
      (isCompact_closedBall 0 1).isBounded hw)
  exact ⟨A, W, w, hnot_schur, isCompact_closedBall 0 1, hw, hnot_sum⟩

/-- **Sharpness of `0 ∈ W` on `Fin 2 → ℝ`**: when `0 ∉ W`, `disturbanceReachableSet A W 0` need
not be contained in `disturbanceReachableSet A W 1` or `minimalRpiSet A W`. -/
theorem exists_not_disturbanceReachableSet_subset_fin_two :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (W : Set (Fin 2 → ℝ)),
      A.IsSchurStable ∧ IsCompact W ∧ Convex ℝ W ∧ (0 : Fin 2 → ℝ) ∉ W ∧
      ¬ (disturbanceReachableSet A W 0 ⊆ disturbanceReachableSet A W 1) ∧
      ¬ (disturbanceReachableSet A W 0 ⊆ minimalRpiSet A W) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := 0
  let v₁ : Fin 2 → ℝ := fun _ ↦ 1
  let W : Set (Fin 2 → ℝ) := {v₁}
  have hv₁_ne : (0 : Fin 2 → ℝ) ≠ v₁ := fun h ↦ by
    have h0 := congr_fun h 0
    norm_num [v₁] at h0
  refine ⟨A, W, Matrix.isSchurStable_zero, isCompact_singleton, convex_singleton v₁,
    fun h0 ↦ hv₁_ne (Set.mem_singleton_iff.mp h0), ?_, ?_⟩
  · intro hsub
    have hmem : (0 : Fin 2 → ℝ) ∈ disturbanceReachableSet A W 1 := hsub rfl
    rw [disturbanceReachableSet_one] at hmem
    exact hv₁_ne (Set.mem_singleton_iff.mp hmem)
  · intro hsub
    obtain ⟨w, hw, hsum⟩ := hsub (rfl : (0 : Fin 2 → ℝ) ∈ disturbanceReachableSet A W 0)
    have hfin : HasSum (fun i : ℕ ↦ (A ^ i) *ᵥ w i) (w 0) := by
      simpa [A] using
        (hasSum_ite_eq (0 : ℕ) (w 0)).congr_fun fun i ↦ by
          cases i with
          | zero => simp
          | succ k => simp [zero_pow (Nat.succ_ne_zero k)]
    have hw0_eq : w 0 = 0 := hfin.unique hsum
    exact hv₁_ne (hw0_eq.symm.trans (Set.mem_singleton_iff.mp (hw 0)))

/-- **Sharpness of `0 < s` / `Bornology.IsBounded W` in Raković's theorem on `Fin 2 → ℝ`**: at
`s = 0` with unbounded closed convex `W = Set.univ` and `α = 1 / 2`, `(A ^ 0) *ᵥ w ∈ α • W`
holds for all `w ∈ W`, yet `(1 - α)⁻¹ • disturbanceReachableSet A W 0` is `{0}` and is not
robustly positively invariant under `W`. -/
theorem exists_not_isRobustPositiveInvariantSet_smul_zero_fin_two :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (W : Set (Fin 2 → ℝ)) (α : ℝ),
      Convex ℝ W ∧ IsClosed W ∧ 0 ∈ W ∧ α ∈ Set.Ico (0 : ℝ) 1 ∧
      (∀ w ∈ W, (A ^ 0) *ᵥ w ∈ α • W) ∧
      ¬ Dynamics.IsRobustPositiveInvariantSet (fun e w ↦ A *ᵥ e + w) Set.univ W
          ((1 - α)⁻¹ • disturbanceReachableSet A W 0) := by
  refine ⟨0, Set.univ, 1 / 2, convex_univ, isClosed_univ, trivial, ⟨by norm_num, by norm_num⟩,
    fun w _ ↦ Set.mem_smul_set.mpr ⟨(2 : ℝ) • w, trivial, by simp [smul_smul]⟩, fun hrpi ↦ ?_⟩
  have h0 : (0 : Fin 2 → ℝ) ∈ ((1 - (1 / 2 : ℝ))⁻¹ •
      disturbanceReachableSet (0 : Matrix (Fin 2) (Fin 2) ℝ) Set.univ 0) :=
    zero_mem_smul_disturbanceReachableSet trivial (1 / 2 : ℝ) 0
  have hstep := hrpi.step_mem h0 (w := fun _ ↦ 1) trivial
  rcases Set.mem_smul_set.mp hstep with ⟨y, hy, hy_eq⟩
  rw [disturbanceReachableSet_zero, Set.mem_singleton_iff] at hy
  subst hy
  simp only [smul_zero, zero_mulVec, zero_add] at hy_eq
  have hc := congr_fun hy_eq 0
  norm_num at hc

end FinTwoWitnesses

end Matrix

end PaperLib
