module

public import PaperLib.Dynamics.InfiniteDimensional.CompleteTrajectory
public import PaperLib.Dynamics.Semigroup.BoxDimension
public import PaperLib.Dynamics.Semigroup.PrecompactPseudometric
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.Analysis.Normed.Operator.Compact.Ehrling

/-!
# Compact Seminorms, Quasi-Stability Squeezing, and Second-Order Fractal Dimension

Chueshov (2015) compact-seminorm quasi-stability theory on real normed and Banach spaces:
compact seminorms and Ehrling compactness inequalities, packing numbers and one- and two-sided
squeezing, the second-order lifted path subspace and stabilizability dimension theorem,
time-Lipschitz regularity of complete trajectories, and sharpness counterexamples.

## Main declarations

* `Dynamics.Semigroup.IsCompactSeminorm`, `Dynamics.Semigroup.IsCompactSeminorm.ehrling`,
  `Dynamics.Semigroup.isCompactSeminorm_comp_isCompactOperator`,
  `Dynamics.Semigroup.seminormPackingNumber`.
* `Dynamics.Semigroup.hasFiniteUpperBoxDim_of_compactSeminorm_squeezing`,
  `Dynamics.Semigroup.hasFiniteUpperBoxDim_of_twoSided_compactSeminorm_squeezing`,
  `Dynamics.Semigroup.hasFiniteUpperBoxDim_of_sq_twoSided_compactSeminorm_squeezing`.
* `Dynamics.Semigroup.SecondOrderPathSpace`, `Dynamics.Semigroup.pathSupSeminorm`,
  `Dynamics.Semigroup.hasFiniteUpperBoxDim_of_secondOrder_stabilizability`,
  `Dynamics.Semigroup.lipschitz_completeTrajectory_of_stabilizability`.
-/

@[expose] public section

namespace Dynamics.Semigroup

open PaperLib.Dynamics.Semigroup

/-! ### Compact seminorms and Ehrling compactness inequalities -/

section CompactSeminorm
open Set Filter Topology Bornology Metric
variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- A function $n : E \to \mathbb{R}$ on a real seminormed space is a *compact seminorm* if it is a
seminorm ($n(0) = 0$, $n(x) \ge 0$, $n(c x) = |c| n(x)$, $n(x + y) \le n(x) + n(y)$) such that
every bounded sequence in $E$ has a subsequence Cauchy for $(x, y) \mapsto n(x - y)$. -/
def IsCompactSeminorm (n : E → ℝ) : Prop :=
  n 0 = 0 ∧ (∀ x : E, 0 ≤ n x) ∧ (∀ (c : ℝ) (x : E), n (c • x) = |c| * n x) ∧
    (∀ x y : E, n (x + y) ≤ n x + n y) ∧ ∀ u : ℕ → E, IsBounded (range u) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ k ≥ N, n (u (φ m) - u (φ k)) < ε

/-- Function-level definitional equality for `Dynamics.Semigroup.IsCompactSeminorm`. -/
lemma isCompactSeminorm_def :
    IsCompactSeminorm (E := E) = fun n ↦
      n 0 = 0 ∧ (∀ x : E, 0 ≤ n x) ∧ (∀ (c : ℝ) (x : E), n (c • x) = |c| * n x) ∧
        (∀ x y : E, n (x + y) ≤ n x + n y) ∧ ∀ u : ℕ → E, IsBounded (range u) →
          ∃ φ : ℕ → ℕ, StrictMono φ ∧
            ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ k ≥ N, n (u (φ m) - u (φ k)) < ε := rfl

/-- Unfolding characterization of `Dynamics.Semigroup.IsCompactSeminorm`. -/
lemma isCompactSeminorm_iff {n : E → ℝ} :
    IsCompactSeminorm n ↔
      n 0 = 0 ∧ (∀ x : E, 0 ≤ n x) ∧ (∀ (c : ℝ) (x : E), n (c • x) = |c| * n x) ∧
        (∀ x y : E, n (x + y) ≤ n x + n y) ∧ ∀ u : ℕ → E, IsBounded (range u) →
          ∃ φ : ℕ → ℕ, StrictMono φ ∧
            ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ k ≥ N, n (u (φ m) - u (φ k)) < ε := Iff.rfl

/-- A compact seminorm vanishes at `0`. -/
lemma IsCompactSeminorm.map_zero {n : E → ℝ} (hn : IsCompactSeminorm n) : n 0 = 0 := hn.1

/-- A compact seminorm is everywhere nonnegative. -/
lemma IsCompactSeminorm.nonneg {n : E → ℝ} (hn : IsCompactSeminorm n) (x : E) : 0 ≤ n x := hn.2.1 x

/-- A compact seminorm is absolutely homogeneous. -/
lemma IsCompactSeminorm.map_smul {n : E → ℝ} (hn : IsCompactSeminorm n) (c : ℝ) (x : E) :
    n (c • x) = |c| * n x := hn.2.2.1 c x

/-- A compact seminorm is invariant under negation. -/
lemma IsCompactSeminorm.map_neg {n : E → ℝ} (hn : IsCompactSeminorm n) (x : E) : n (-x) = n x := by
  simpa [neg_one_smul] using hn.map_smul (-1) x

/-- A compact seminorm satisfies the triangle inequality. -/
lemma IsCompactSeminorm.triangle {n : E → ℝ} (hn : IsCompactSeminorm n) (x y : E) :
    n (x + y) ≤ n x + n y := hn.2.2.2.1 x y

/-- A compact seminorm satisfies `n (x - y) ≤ n x + n y`. -/
lemma IsCompactSeminorm.sub_le {n : E → ℝ} (hn : IsCompactSeminorm n) (x y : E) :
    n (x - y) ≤ n x + n y := by simpa [sub_eq_add_neg, hn.map_neg] using hn.triangle x (-y)

/-- Difference triangle inequality `n (x - z) ≤ n (x - y) + n (y - z)` for a compact seminorm. -/
lemma IsCompactSeminorm.sub_triangle {n : E → ℝ} (hn : IsCompactSeminorm n) (x y z : E) :
    n (x - z) ≤ n (x - y) + n (y - z) := by
  simpa [sub_add_sub_cancel] using hn.triangle (x - y) (y - z)

/-- Reverse triangle inequality `|n x - n y| ≤ n (x - y)` for a compact seminorm. -/
lemma IsCompactSeminorm.abs_sub_le {n : E → ℝ} (hn : IsCompactSeminorm n) (x y : E) :
    |n x - n y| ≤ n (x - y) := by
  refine abs_sub_le_iff.mpr ⟨?_, ?_⟩
  · linarith [show n x ≤ n (x - y) + n y by simpa [sub_add_cancel] using hn.triangle (x - y) y]
  · have hsym : n (y - x) = n (x - y) := by simpa [neg_sub] using hn.map_neg (x - y)
    linarith [show n y ≤ n (y - x) + n x by simpa [sub_add_cancel] using hn.triangle (y - x) x]

/-- Every bounded sequence in `E` admits a subsequence Cauchy for `(x, y) ↦ n (x - y)`. -/
lemma IsCompactSeminorm.exists_subseq_cauchy {n : E → ℝ} (hn : IsCompactSeminorm n)
    {u : ℕ → E} (hu : IsBounded (range u)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ k ≥ N, n (u (φ m) - u (φ k)) < ε := hn.2.2.2.2 u hu

/-- A compact seminorm induces a sequentially precompact pseudometric on every bounded `B ⊆ E`. -/
lemma IsCompactSeminorm.isPrecompactPseudometricOn {n : E → ℝ} (hn : IsCompactSeminorm n)
    {B : Set E} (hB : IsBounded B) : IsPrecompactPseudometricOn (fun x y ↦ n (x - y)) B :=
  ⟨fun x _ ↦ by simp [hn.map_zero], fun x _ y _ ↦ hn.nonneg _,
    fun x _ y _ ↦ by simpa [neg_sub] using (hn.map_neg (x - y)).symm,
    fun x _ y _ z _ ↦ hn.sub_triangle x y z,
    fun u hu ↦ hn.exists_subseq_cauchy (hB.subset (range_subset_iff.mpr hu))⟩

/-- A compact seminorm induces a sequentially precompact pseudometric on every closed ball. -/
lemma IsCompactSeminorm.isPrecompactPseudometricOn_closedBall {n : E → ℝ}
    (hn : IsCompactSeminorm n) (x₀ : E) (r : ℝ) :
    IsPrecompactPseudometricOn (fun x y ↦ n (x - y)) (closedBall x₀ r) :=
  hn.isPrecompactPseudometricOn isBounded_closedBall

/-- Characterization of `IsCompactSeminorm` via `IsPrecompactPseudometricOn` on bounded sets. -/
theorem isCompactSeminorm_iff_isPrecompactPseudometricOn {n : E → ℝ} :
    IsCompactSeminorm n ↔
      n 0 = 0 ∧ (∀ x : E, 0 ≤ n x) ∧ (∀ (c : ℝ) (x : E), n (c • x) = |c| * n x) ∧
        (∀ x y : E, n (x + y) ≤ n x + n y) ∧
        ∀ B : Set E, IsBounded B → IsPrecompactPseudometricOn (fun x y ↦ n (x - y)) B :=
  ⟨fun hn ↦ ⟨hn.map_zero, hn.nonneg, hn.map_smul, hn.triangle,
      fun _ hB ↦ hn.isPrecompactPseudometricOn hB⟩,
    fun ⟨h0, hnn, hsmul, htri, hprec⟩ ↦ ⟨h0, hnn, hsmul, htri,
      fun u hu ↦ (hprec (range u) hu).exists_subseq_cauchy u mem_range_self⟩⟩

/-- A compact seminorm vanishes on every element of zero ambient norm. -/
lemma IsCompactSeminorm.eq_zero_of_norm_eq_zero {n : E → ℝ} (hn : IsCompactSeminorm n)
    {x : E} (hx : ‖x‖ = 0) : n x = 0 := by
  by_contra hne
  have hpos : 0 < n x := lt_of_le_of_ne (hn.nonneg x) (Ne.symm hne)
  let u : ℕ → E := fun k ↦ (k : ℝ) • x
  have hu : IsBounded (range u) := isBounded_iff_forall_norm_le.mpr
    ⟨0, by rintro _ ⟨k, rfl⟩; simp [u, norm_smul, hx]⟩
  rcases hn.exists_subseq_cauchy hu with ⟨φ, hφ, hc⟩
  rcases hc (n x) hpos with ⟨N, hN⟩
  have hlt := hN (N + 1) (Nat.le_succ N) N le_rfl
  rw [show u (φ (N + 1)) - u (φ N) = ((φ (N + 1) : ℝ) - (φ N : ℝ)) • x by simp [u, sub_smul],
    hn.map_smul] at hlt
  have hge : (1 : ℝ) ≤ (φ (N + 1) : ℝ) - (φ N : ℝ) := by
    have : φ N < φ (N + 1) := hφ (lt_add_one N)
    exact_mod_cast (by omega : (1 : ℤ) ≤ (φ (N + 1) : ℤ) - (φ N : ℤ))
  rw [abs_of_pos (by linarith)] at hlt; nlinarith

/-- Every compact seminorm on a real seminormed space is automatically bounded:
`∃ C ≥ 0, ∀ x : E, n x ≤ C * ‖x‖`. -/
theorem IsCompactSeminorm.exists_const_le_norm {n : E → ℝ} (hn : IsCompactSeminorm n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : E, n x ≤ C * ‖x‖ := by
  by_contra! hcon
  have hunit : ∀ k : ℕ, ∃ y : E, ‖y‖ = 1 ∧ ((k : ℝ) + 1) < n y := fun k ↦ by
    obtain ⟨x, hx⟩ := hcon ((k : ℝ) + 1) (by positivity)
    have hx_pos : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg x) (Ne.symm fun h0 ↦ by
      rw [hn.eq_zero_of_norm_eq_zero h0, h0, mul_zero] at hx; exact lt_irrefl 0 hx)
    refine ⟨‖x‖⁻¹ • x, ?_, ?_⟩
    · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hx_pos.le), inv_mul_cancel₀ hx_pos.ne']
    · rw [hn.map_smul, abs_of_nonneg (inv_nonneg.mpr hx_pos.le)]
      exact (lt_inv_mul_iff₀' hx_pos).mpr (by simpa [mul_comm] using hx)
  choose u hu_norm hu_gt using hunit
  rcases hn.exists_subseq_cauchy (isBounded_iff_forall_norm_le.mpr
    ⟨1, by rintro _ ⟨k, rfl⟩; exact (hu_norm k).le⟩) with ⟨φ, hφ, hcauchy⟩
  rcases hcauchy 1 zero_lt_one with ⟨N, hN⟩
  let B : ℝ := n (u (φ N)) + 1
  let m : ℕ := max N (⌈max B 0⌉₊ + 1)
  have h1 : B ≤ (⌈max B 0⌉₊ : ℝ) := (le_max_left B 0).trans (Nat.le_ceil _)
  have h2 : (⌈max B 0⌉₊ : ℝ) + 1 ≤ (φ m : ℝ) := by
    exact_mod_cast (le_max_right N (⌈max B 0⌉₊ + 1)).trans (hφ.id_le m)
  linarith [(le_abs_self _).trans (hn.abs_sub_le (u (φ m)) (u (φ N))),
    hN m (le_max_left _ _) N le_rfl, hu_gt (φ m)]

/-- The identically zero functional is a compact seminorm on any real seminormed space. -/
lemma isCompactSeminorm_zero : IsCompactSeminorm (fun _ : E ↦ (0 : ℝ)) :=
  ⟨rfl, fun _ ↦ le_rfl, fun _ _ ↦ by simp, fun _ _ ↦ by simp,
    fun _ _ ↦ ⟨id, strictMono_id, fun _ hε ↦ ⟨0, fun _ _ _ _ ↦ hε⟩⟩⟩

/-- Scaling a compact seminorm by `c ≥ 0` yields a compact seminorm. -/
lemma IsCompactSeminorm.const_mul {n : E → ℝ} (hn : IsCompactSeminorm n)
    {c : ℝ} (hc : 0 ≤ c) : IsCompactSeminorm (fun x ↦ c * n x) := by
  refine ⟨by simp [hn.map_zero], fun x ↦ mul_nonneg hc (hn.nonneg x),
    fun a x ↦ by dsimp only; rw [hn.map_smul]; ring,
    fun x y ↦ by dsimp only; linarith [mul_le_mul_of_nonneg_left (hn.triangle x y) hc],
    fun u hu ↦ ?_⟩
  rcases hc.eq_or_lt with rfl | hc_pos
  · exact ⟨id, strictMono_id, fun _ hε ↦ ⟨0, fun _ _ _ _ ↦ by simpa using hε⟩⟩
  · rcases hn.exists_subseq_cauchy hu with ⟨φ, hφ, hcauchy⟩
    refine ⟨φ, hφ, fun ε hε ↦ ?_⟩
    rcases hcauchy (ε / c) (div_pos hε hc_pos) with ⟨N, hN⟩
    exact ⟨N, fun m hm k hk ↦
      (mul_lt_mul_of_pos_left (hN m hm k hk) hc_pos).trans_eq (mul_div_cancel₀ ε hc_pos.ne')⟩

/-- The sum of two compact seminorms is a compact seminorm. -/
lemma IsCompactSeminorm.add {n₁ n₂ : E → ℝ} (hn₁ : IsCompactSeminorm n₁)
    (hn₂ : IsCompactSeminorm n₂) : IsCompactSeminorm (fun x ↦ n₁ x + n₂ x) := by
  refine ⟨by simp [hn₁.map_zero, hn₂.map_zero], fun x ↦ add_nonneg (hn₁.nonneg x) (hn₂.nonneg x),
    fun c x ↦ by dsimp only; rw [hn₁.map_smul, hn₂.map_smul, mul_add],
    fun x y ↦ by dsimp only; linarith [hn₁.triangle x y, hn₂.triangle x y], fun u hu ↦ ?_⟩
  rcases hn₁.exists_subseq_cauchy hu with ⟨φ₁, hφ₁, hc₁⟩
  rcases hn₂.exists_subseq_cauchy (u := u ∘ φ₁) (hu.subset (range_comp_subset_range φ₁ u)) with
    ⟨φ₂, hφ₂, hc₂⟩
  refine ⟨φ₁ ∘ φ₂, hφ₁.comp hφ₂, fun ε hε ↦ ?_⟩
  rcases hc₁ (ε / 2) (half_pos hε) with ⟨N₁, hN₁⟩
  rcases hc₂ (ε / 2) (half_pos hε) with ⟨N₂, hN₂⟩
  refine ⟨max N₁ N₂, fun m hm k hk ↦ ?_⟩
  have h1 := hN₁ (φ₂ m) (((le_max_left N₁ N₂).trans hm).trans (hφ₂.id_le m))
    (φ₂ k) (((le_max_left N₁ N₂).trans hk).trans (hφ₂.id_le k))
  have h2 := hN₂ m ((le_max_right N₁ N₂).trans hm) k ((le_max_right N₁ N₂).trans hk)
  simp only [Function.comp_apply] at h2 ⊢; linarith

/-- The pointwise maximum of two compact seminorms is a compact seminorm. -/
lemma IsCompactSeminorm.max {n₁ n₂ : E → ℝ} (hn₁ : IsCompactSeminorm n₁)
    (hn₂ : IsCompactSeminorm n₂) : IsCompactSeminorm (fun x ↦ max (n₁ x) (n₂ x)) := by
  refine ⟨by simp [hn₁.map_zero, hn₂.map_zero], fun x ↦ le_max_of_le_left (hn₁.nonneg x),
    fun c x ↦ by dsimp only; rw [hn₁.map_smul, hn₂.map_smul, mul_max_of_nonneg _ _ (abs_nonneg c)],
    fun x y ↦ max_le ((hn₁.triangle x y).trans (add_le_add (le_max_left _ _) (le_max_left _ _)))
      ((hn₂.triangle x y).trans (add_le_add (le_max_right _ _) (le_max_right _ _))),
    fun u hu ↦ ?_⟩
  rcases (hn₁.add hn₂).exists_subseq_cauchy hu with ⟨φ, hφ, hc⟩
  refine ⟨φ, hφ, fun ε hε ↦ ?_⟩
  rcases hc ε hε with ⟨N, hN⟩
  exact ⟨N, fun m hm k hk ↦ (max_le (by linarith [hn₂.nonneg (u (φ m) - u (φ k))])
    (by linarith [hn₁.nonneg (u (φ m) - u (φ k))])).trans_lt (hN m hm k hk)⟩

/-- Composition of the norm with a compact linear operator `K : E →L[ℝ] Z` defines a compact
seminorm `x ↦ ‖K x‖` on `E`. -/
theorem isCompactSeminorm_comp_isCompactOperator {Z : Type*} [SeminormedAddCommGroup Z]
    [NormedSpace ℝ Z] {K : E →L[ℝ] Z} (hK : IsCompactOperator K) :
    IsCompactSeminorm (fun x ↦ ‖K x‖) := by
  refine ⟨by simp, fun _ ↦ norm_nonneg _,
    fun c x ↦ by dsimp only; rw [map_smul, norm_smul, Real.norm_eq_abs],
    fun x y ↦ by dsimp only; rw [map_add]; exact norm_add_le _ _, fun u hu ↦ ?_⟩
  rcases hK.image_subset_compact_of_bounded hu with ⟨C, hC_comp, hC_sub⟩
  rcases hC_comp.isSeqCompact (fun n ↦ hC_sub ⟨u n, mem_range_self n, rfl⟩) with ⟨z, -, φ, hφ, hlim⟩
  refine ⟨φ, hφ, fun ε hε ↦ ?_⟩
  rcases Metric.cauchySeq_iff.mp hlim.cauchySeq ε hε with ⟨N, hN⟩
  exact ⟨N, fun m hm k hk ↦ by
    simpa [Function.comp_apply, dist_eq_norm, ← map_sub] using hN m hm k hk⟩

omit [NormedSpace ℝ E] in
private lemma ehrling_sq_of_linear {n₁ n₂ : E → ℝ} (hn₁ : ∀ x, 0 ≤ n₁ x)
    (h_lin : ∀ δ > 0, ∃ C ≥ 0, ∀ x : E, n₁ x ≤ δ * ‖x‖ + C * n₂ x) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : E, n₁ x ^ 2 ≤ ε * ‖x‖ ^ 2 + C * n₂ x ^ 2 := by
  let δ : ℝ := Real.sqrt (ε / 2)
  rcases h_lin δ (Real.sqrt_pos.mpr (half_pos hε)) with ⟨C₁, hC₁, hbound⟩
  refine ⟨2 * C₁ ^ 2, by positivity, fun x ↦ ?_⟩
  have h2 := pow_le_pow_left₀ (hn₁ x) (hbound x) 2
  have h3 : (δ * ‖x‖ + C₁ * n₂ x) ^ 2 ≤ 2 * (δ * ‖x‖) ^ 2 + 2 * (C₁ * n₂ x) ^ 2 := by
    nlinarith [sq_nonneg (δ * ‖x‖ - C₁ * n₂ x)]
  have h4 : 2 * (δ * ‖x‖) ^ 2 + 2 * (C₁ * n₂ x) ^ 2 = ε * ‖x‖ ^ 2 + (2 * C₁ ^ 2) * n₂ x ^ 2 := by
    calc 2 * (δ * ‖x‖) ^ 2 + 2 * (C₁ * n₂ x) ^ 2
        = 2 * δ ^ 2 * ‖x‖ ^ 2 + (2 * C₁ ^ 2) * n₂ x ^ 2 := by ring
      _ = ε * ‖x‖ ^ 2 + (2 * C₁ ^ 2) * n₂ x ^ 2 := by rw [Real.sq_sqrt (half_pos hε).le]; ring
  linarith

/-- **Abstract Ehrling compactness lemma** for a compact seminorm `n₁` and a positively
homogeneous functional `n₂ ≥ 0` that sequentially detects `n₁`-zero on bounded `n₁`-Cauchy
sequences. -/
theorem IsCompactSeminorm.ehrling {n₁ n₂ : E → ℝ} (hn₁ : IsCompactSeminorm n₁)
    (hn₂_nn : ∀ x : E, 0 ≤ n₂ x) (hn₂_smul : ∀ (c : ℝ) (x : E), n₂ (c • x) = |c| * n₂ x)
    (h_detect : ∀ u : ℕ → E, IsBounded (range u) →
      (∀ δ > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ k ≥ N, n₁ (u m - u k) < δ) →
      Tendsto (fun k ↦ n₂ (u k)) atTop (𝓝 0) → Tendsto (fun k ↦ n₁ (u k)) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : E, n₁ x ≤ ε * ‖x‖ + C * n₂ x := by
  rcases hn₁.exists_const_le_norm with ⟨M, _, hM⟩
  by_contra! hcon
  have hstep : ∀ k : ℕ, ∃ y : E, ‖y‖ = 1 ∧ ε + ((k : ℝ) + 1) * n₂ y < n₁ y := fun k ↦ by
    obtain ⟨x, hx⟩ := hcon ((k : ℝ) + 1) (by positivity)
    have hnx_pos : 0 < n₁ x := lt_of_le_of_lt (add_nonneg (mul_nonneg hε.le (norm_nonneg x))
      (mul_nonneg (by positivity) (hn₂_nn x))) hx
    have hx_pos : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg x) (Ne.symm fun h0 ↦ by
      rw [hn₁.eq_zero_of_norm_eq_zero h0] at hnx_pos; exact lt_irrefl 0 hnx_pos)
    refine ⟨‖x‖⁻¹ • x, ?_, ?_⟩
    · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hx_pos.le), inv_mul_cancel₀ hx_pos.ne']
    · rw [hn₁.map_smul, hn₂_smul, abs_of_nonneg (inv_nonneg.mpr hx_pos.le)]
      calc ε + ((k : ℝ) + 1) * (‖x‖⁻¹ * n₂ x) =
            ‖x‖⁻¹ * (ε * ‖x‖ + ((k : ℝ) + 1) * n₂ x) := by field_simp [hx_pos.ne']
        _ < ‖x‖⁻¹ * n₁ x := mul_lt_mul_of_pos_left hx (inv_pos.mpr hx_pos)
  choose y hy_norm hy_gt using hstep
  have hy_bdd : IsBounded (range y) := isBounded_iff_forall_norm_le.mpr
    ⟨1, by rintro _ ⟨k, rfl⟩; exact (hy_norm k).le⟩
  rcases hn₁.exists_subseq_cauchy hy_bdd with ⟨φ, hφ, hcauchy⟩
  have hlim₂ : Tendsto (fun j ↦ n₂ (y (φ j))) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ hn₂_nn _) (fun j ↦ ?_) (by simpa using
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul M).comp hφ.tendsto_atTop)
    have h1 : n₁ (y (φ j)) ≤ M := by simpa [hy_norm _] using hM (y (φ j))
    simpa [div_eq_mul_inv, one_div] using
      (le_div_iff₀' (by positivity : (0 : ℝ) < (φ j : ℝ) + 1)).mpr (by linarith [hy_gt (φ j)])
  have hlim₁ := h_detect (fun j ↦ y (φ j))
    (hy_bdd.subset (by rintro _ ⟨j, rfl⟩; exact mem_range_self _)) hcauchy hlim₂
  have hge : ε ≤ 0 := ge_of_tendsto hlim₁ (Eventually.of_forall fun j ↦ by
    linarith [hy_gt (φ j), mul_nonneg (by positivity : (0 : ℝ) ≤ (φ j : ℝ) + 1) (hn₂_nn (y (φ j)))])
  linarith

/-- **Squared abstract Ehrling compactness lemma** under sequential zero-detection. -/
theorem IsCompactSeminorm.ehrling_sq {n₁ n₂ : E → ℝ} (hn₁ : IsCompactSeminorm n₁)
    (hn₂_nn : ∀ x : E, 0 ≤ n₂ x) (hn₂_smul : ∀ (c : ℝ) (x : E), n₂ (c • x) = |c| * n₂ x)
    (h_detect : ∀ u : ℕ → E, IsBounded (range u) →
      (∀ δ > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ k ≥ N, n₁ (u m - u k) < δ) →
      Tendsto (fun k ↦ n₂ (u k)) atTop (𝓝 0) → Tendsto (fun k ↦ n₁ (u k)) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : E, n₁ x ^ 2 ≤ ε * ‖x‖ ^ 2 + C * n₂ x ^ 2 :=
  ehrling_sq_of_linear hn₁.nonneg
    (fun _ hδ ↦ hn₁.ehrling hn₂_nn hn₂_smul h_detect hδ) hε

end CompactSeminorm

section HilbertAndCompactEhrling
open Set Filter Topology Bornology Metric
open scoped RealInnerProductSpace

private lemma exists_subseq_weak_tendsto_hilbert {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {u : ℕ → E} {R : ℝ} (hu : ∀ k : ℕ, ‖u k‖ ≤ R) :
    ∃ (u₀ : E) (φ : ℕ → ℕ), StrictMono φ ∧
      ∀ g : StrongDual ℝ E, Tendsto (fun j ↦ g (u (φ j))) atTop (𝓝 (g u₀)) := by
  have hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E) := fun Φ ↦ by
    let e : E ≃ₗᵢ[ℝ] StrongDual ℝ E := InnerProductSpace.toDual ℝ E
    refine ⟨e.symm (Φ.comp e.toLinearIsometry.toContinuousLinearMap), ?_⟩
    ext f; rw [NormedSpace.dual_def, (e.apply_symm_apply f).symm]
    change ⟪e.symm f, _⟫ = Φ (e (e.symm f)); rw [real_inner_comm]
    exact InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := E) (x := e.symm f)
      (y := Φ.comp e.toLinearIsometry.toContinuousLinearMap)
  obtain ⟨_, ⟨u₀, _, rfl⟩, φ, hφ, hlim⟩ :=
    TauCeti.isSeqCompact_toWeakSpace_of_isCompact
      (TauCeti.isCompact_toWeakSpace_closedBall hrefl 0 R)
      fun k ↦ mem_image_of_mem _ (mem_closedBall_zero_iff.mpr (hu k))
  exact ⟨u₀, φ, hφ, fun g ↦
    ((WeakBilin.eval_continuous (topDualPairing ℝ E).flip g).tendsto (toWeakSpace ℝ E u₀)).comp
      hlim⟩

private lemma exists_strongDual_apply_eq_seminorm {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (p : Seminorm ℝ E) (hp : Continuous p) (x₀ : E) :
    ∃ g : StrongDual ℝ E, g x₀ = p x₀ ∧ ∀ x : E, |g x| ≤ p x := by
  rcases eq_or_ne x₀ 0 with rfl | hx₀
  · exact ⟨0, by simp, fun x ↦ by simp [apply_nonneg p x]⟩
  · let S₀ : Submodule ℝ E := Submodule.span ℝ {x₀}
    have h_uniq : ∀ (a b : ℝ), a • x₀ = b • x₀ → a = b := fun _ _ h ↦ smul_left_injective ℝ hx₀ h
    let cOf : ∀ x ∈ S₀, ℝ := fun _ hx ↦ (Submodule.mem_span_singleton.mp hx).choose
    have hc_spec : ∀ x (hx : x ∈ S₀), cOf x hx • x₀ = x :=
      fun _ hx ↦ (Submodule.mem_span_singleton.mp hx).choose_spec
    let f₀ : Module.Dual ℝ S₀ :=
      { toFun := fun ⟨x, hx⟩ ↦ cOf x hx * p x₀
        map_add' := fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ by
          dsimp only
          have hc : cOf (x + y) (S₀.add_mem hx hy) = cOf x hx + cOf y hy :=
            h_uniq _ _ (by rw [add_smul, hc_spec _ hx, hc_spec _ hy, hc_spec _ (S₀.add_mem hx hy)])
          rw [hc, add_mul]
        map_smul' := fun c ⟨x, hx⟩ ↦ by
          dsimp only [RingHom.id_apply, smul_eq_mul]
          have hc : cOf (c • x) (S₀.smul_mem c hx) = c * cOf x hx :=
            h_uniq _ _ (by rw [mul_smul, hc_spec _ hx, hc_spec _ (S₀.smul_mem c hx)])
          rw [hc, mul_assoc] }
    have hf₀_le : ∀ x : S₀, f₀ x ≤ p x := fun ⟨x, hx⟩ ↦ by
      have hpx : p x = |cOf x hx| * p x₀ := by
        simpa [hc_spec x hx] using map_smul_eq_mul p (cOf x hx) x₀
      change cOf x hx * p x₀ ≤ p x
      rw [hpx]; exact mul_le_mul_of_nonneg_right (le_abs_self _) (apply_nonneg p x₀)
    obtain ⟨g, hg_ext, hg_le⟩ :=
      Module.Dual.exists_continuous_extension_of_le_seminorm_real S₀ f₀ hp hf₀_le
    have hx₀_mem : x₀ ∈ S₀ := Submodule.subset_span (mem_singleton x₀)
    have hsc : cOf x₀ hx₀_mem = 1 := h_uniq _ _ ((hc_spec x₀ hx₀_mem).trans (one_smul ℝ x₀).symm)
    exact ⟨g, by simpa [f₀, hsc] using hg_ext ⟨x₀, hx₀_mem⟩, hg_le⟩

section HilbertSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private lemma tendsto_zero_of_hilbert_cauchy_of_continuous {n₁ n₂ : E → ℝ}
    (hn₁ : IsCompactSeminorm n₁)
    (hn₂_smul : ∀ (c : ℝ) (x : E), n₂ (c • x) = |c| * n₂ x)
    (hn₂_tri : ∀ x y : E, n₂ (x + y) ≤ n₂ x + n₂ y) (hn₂_cont : Continuous n₂)
    (h_ker : ∀ x : E, n₂ x = 0 → n₁ x = 0) (u : ℕ → E) (hu_bdd : IsBounded (range u))
    (hu_cauchy : ∀ δ > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ k ≥ N, n₁ (u m - u k) < δ)
    (hlim₂ : Tendsto (fun k ↦ n₂ (u k)) atTop (𝓝 0)) :
    Tendsto (fun k ↦ n₁ (u k)) atTop (𝓝 0) := by
  rcases hu_bdd.subset_closedBall 0 with ⟨R, hR⟩
  rcases exists_subseq_weak_tendsto_hilbert
    (fun k ↦ mem_closedBall_zero_iff.mp (hR (mem_range_self k))) with ⟨u₀, φ, hφ, hweak⟩
  let p₂ : Seminorm ℝ E :=
    { toFun := n₂, map_zero' := by simpa using hn₂_smul 0 0, add_le' := hn₂_tri,
      neg' := fun x ↦ by simpa [neg_one_smul] using hn₂_smul (-1) x, smul' := hn₂_smul }
  have hu₀_n₂ : n₂ u₀ = 0 := by
    obtain ⟨g, hgu₀, hg_le⟩ := exists_strongDual_apply_eq_seminorm p₂ hn₂_cont u₀
    have hg_zero : Tendsto (fun j ↦ g (u (φ j))) atTop (𝓝 0) := squeeze_zero_norm
      (fun j ↦ by
        have h : |g (u (φ j))| ≤ n₂ (u (φ j)) := hg_le _
        simpa [Real.norm_eq_abs] using h) (hlim₂.comp hφ.tendsto_atTop)
    have hg_eq0 : g u₀ = 0 := tendsto_nhds_unique (hweak g) hg_zero
    change p₂ u₀ = 0; linarith
  let p₁ : Seminorm ℝ E :=
    { toFun := n₁, map_zero' := hn₁.map_zero, add_le' := hn₁.triangle,
      neg' := hn₁.map_neg, smul' := hn₁.map_smul }
  have hp₁_cont : Continuous p₁ := by
    rcases hn₁.exists_const_le_norm with ⟨M₁, hM₁, hM₁_le⟩
    refine Metric.continuous_iff.mpr fun x ε hε ↦ ⟨ε / (M₁ + 1), by positivity, fun y hy ↦ ?_⟩
    rw [Real.dist_eq]; change |n₁ y - n₁ x| < ε
    have h1 : |n₁ y - n₁ x| ≤ M₁ * (ε / (M₁ + 1)) :=
      ((hn₁.abs_sub_le y x).trans ((hM₁_le (y - x)).trans_eq (by rw [dist_eq_norm]))).trans
        (mul_le_mul_of_nonneg_left hy.le hM₁)
    have h3 : M₁ * (ε / (M₁ + 1)) + ε / (M₁ + 1) = ε := by
      field_simp [show M₁ + 1 ≠ 0 by positivity]
    linarith [show (0 : ℝ) < ε / (M₁ + 1) by positivity]
  have hsub_n₁ : ∀ ε > 0, ∃ N : ℕ, ∀ j ≥ N, n₁ (u (φ j) - u₀) ≤ ε := fun ε hε ↦ by
    rcases hu_cauchy ε hε with ⟨N, hN⟩
    refine ⟨N, fun j hj ↦ ?_⟩
    obtain ⟨g, hgv, hg_le⟩ := exists_strongDual_apply_eq_seminorm p₁ hp₁_cont (u (φ j) - u₀)
    have hg_weak : Tendsto (fun k ↦ g (u (φ j) - u (φ k))) atTop (𝓝 (g (u (φ j) - u₀))) := by
      simpa [map_sub] using tendsto_const_nhds.sub (hweak g)
    change p₁ (u (φ j) - u₀) ≤ ε; rw [← hgv]
    exact le_of_tendsto hg_weak (eventually_atTop.mpr ⟨N, fun k hk ↦
      ((le_abs_self _).trans (hg_le _)).trans
        (hN (φ j) (hj.trans (hφ.id_le j)) (φ k) (hk.trans (hφ.id_le k))).le⟩)
  rw [Metric.tendsto_nhds]; intro ε hε
  rcases hu_cauchy (ε / 2) (half_pos hε) with ⟨N₁, hN₁⟩
  rcases hsub_n₁ (ε / 2) (half_pos hε) with ⟨N₂, hN₂⟩
  let j : ℕ := max N₁ N₂
  refine eventually_atTop.mpr ⟨N₁, fun m hm ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hn₁.nonneg (u m))]
  have ha : n₁ (u m) ≤ n₁ (u m - u (φ j)) + n₁ (u (φ j)) := by
    simpa [sub_add_cancel] using hn₁.triangle (u m - u (φ j)) (u (φ j))
  have hb : n₁ (u (φ j)) ≤ n₁ (u (φ j) - u₀) + n₁ u₀ := by
    simpa [sub_add_cancel] using hn₁.triangle (u (φ j) - u₀) u₀
  linarith [hN₁ m hm (φ j) ((le_max_left N₁ N₂).trans (hφ.id_le j)),
    hN₂ j (le_max_right N₁ N₂), h_ker u₀ hu₀_n₂]

/-- **Hilbert-space Ehrling compactness lemma** for a compact seminorm `n₁` and a continuous
seminorm `n₂` on a real Hilbert space `E` satisfying `n₂ x = 0 → n₁ x = 0`. -/
theorem IsCompactSeminorm.ehrling_of_continuous {n₁ n₂ : E → ℝ} (hn₁ : IsCompactSeminorm n₁)
    (hn₂_nn : ∀ x : E, 0 ≤ n₂ x) (hn₂_smul : ∀ (c : ℝ) (x : E), n₂ (c • x) = |c| * n₂ x)
    (hn₂_tri : ∀ x y : E, n₂ (x + y) ≤ n₂ x + n₂ y)
    (hn₂_cont : Continuous n₂) (h_ker : ∀ x : E, n₂ x = 0 → n₁ x = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : E, n₁ x ≤ ε * ‖x‖ + C * n₂ x :=
  hn₁.ehrling hn₂_nn hn₂_smul
    (tendsto_zero_of_hilbert_cauchy_of_continuous hn₁ hn₂_smul hn₂_tri hn₂_cont h_ker) hε

/-- **Squared Hilbert-space Ehrling compactness lemma** on a real Hilbert space `E`. -/
theorem IsCompactSeminorm.ehrling_sq_of_continuous {n₁ n₂ : E → ℝ} (hn₁ : IsCompactSeminorm n₁)
    (hn₂_nn : ∀ x : E, 0 ≤ n₂ x) (hn₂_smul : ∀ (c : ℝ) (x : E), n₂ (c • x) = |c| * n₂ x)
    (hn₂_tri : ∀ x y : E, n₂ (x + y) ≤ n₂ x + n₂ y)
    (hn₂_cont : Continuous n₂) (h_ker : ∀ x : E, n₂ x = 0 → n₁ x = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : E, n₁ x ^ 2 ≤ ε * ‖x‖ ^ 2 + C * n₂ x ^ 2 :=
  hn₁.ehrling_sq hn₂_nn hn₂_smul
    (tendsto_zero_of_hilbert_cauchy_of_continuous hn₁ hn₂_smul hn₂_tri hn₂_cont h_ker) hε

/-- **Hilbert-space Ehrling lemma for a continuous linear map** `J : E →L[ℝ] H`. -/
theorem IsCompactSeminorm.ehrling_of_injective_clm {H : Type*} [SeminormedAddCommGroup H]
    [NormedSpace ℝ H] {n₁ : E → ℝ} (hn₁ : IsCompactSeminorm n₁) {J : E →L[ℝ] H}
    (hJ : ∀ x : E, ‖J x‖ = 0 → n₁ x = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : E, n₁ x ≤ ε * ‖x‖ + C * ‖J x‖ :=
  hn₁.ehrling_of_continuous (fun _ ↦ norm_nonneg _)
    (fun c x ↦ by rw [J.map_smul, norm_smul, Real.norm_eq_abs])
    (fun x y ↦ by rw [J.map_add]; exact norm_add_le _ _) J.continuous.norm hJ hε

/-- **Squared Hilbert-space Ehrling lemma for a continuous linear map** `J : E →L[ℝ] H`. -/
theorem IsCompactSeminorm.ehrling_sq_of_injective_clm {H : Type*} [SeminormedAddCommGroup H]
    [NormedSpace ℝ H] {n₁ : E → ℝ} (hn₁ : IsCompactSeminorm n₁) {J : E →L[ℝ] H}
    (hJ : ∀ x : E, ‖J x‖ = 0 → n₁ x = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : E, n₁ x ^ 2 ≤ ε * ‖x‖ ^ 2 + C * ‖J x‖ ^ 2 :=
  hn₁.ehrling_sq_of_continuous (fun _ ↦ norm_nonneg _)
    (fun c x ↦ by rw [J.map_smul, norm_smul, Real.norm_eq_abs])
    (fun x y ↦ by rw [J.map_add]; exact norm_add_le _ _) J.continuous.norm hJ hε
end HilbertSpace

/-- **Compact-operator Ehrling inequality**: if `K : E →L[ℝ] Y` is compact and `J : Y →L[ℝ] Z` is
injective, then `‖K x‖ ≤ ε * ‖x‖ + C * ‖J (K x)‖` on any real seminormed space `E`. -/
theorem IsCompactSeminorm.ehrling_of_isCompactOperator {E Y Z : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] [SeminormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z]
    [NormedSpace ℝ Z] {K : E →L[ℝ] Y} (hK : IsCompactOperator K) {J : Y →L[ℝ] Z}
    (hJ : Function.Injective J) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : E, ‖K x‖ ≤ ε * ‖x‖ + C * ‖J (K x)‖ :=
  hK.exists_norm_le_mul_norm_add_mul_norm hJ hε

/-- **Squared compact-operator Ehrling inequality** for `K : E →L[ℝ] Y` compact and
`J : Y →L[ℝ] Z` injective. -/
theorem IsCompactSeminorm.ehrling_sq_of_isCompactOperator {E Y Z : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] {K : E →L[ℝ] Y} (hK : IsCompactOperator K)
    {J : Y →L[ℝ] Z} (hJ : Function.Injective J) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : E, ‖K x‖ ^ 2 ≤ ε * ‖x‖ ^ 2 + C * ‖J (K x)‖ ^ 2 :=
  ehrling_sq_of_linear (fun _ ↦ norm_nonneg _)
    (fun _ hδ ↦ hK.exists_norm_le_mul_norm_add_mul_norm hJ hδ) hε
end HilbertAndCompactEhrling

/-! ### Compact-seminorm packing numbers and two-sided squeezing -/

section CompactSeminormSqueezing
open Set Metric Bornology
section Packing
variable {E : Type*} [SeminormedAddCommGroup E]

/-- Maximal cardinality of a `ρ`-separated subset (with respect to `(x, y) ↦ n (x - y)`) inside
`Metric.closedBall (0 : E) 1`. -/
noncomputable def seminormPackingNumber (n : E → ℝ) (ρ : ℝ) : ℕ :=
  sSup {k : ℕ | ∃ G : Finset E, (G : Set E) ⊆ closedBall 0 1 ∧ G.card = k ∧
    ∀ x ∈ G, ∀ y ∈ G, x ≠ y → ρ < n (x - y)}

/-- Definitional `sSup` formula for `Dynamics.Semigroup.seminormPackingNumber`. -/
lemma seminormPackingNumber_def (n : E → ℝ) (ρ : ℝ) :
    seminormPackingNumber (E := E) n ρ =
      sSup {k : ℕ | ∃ G : Finset E, (G : Set E) ⊆ closedBall 0 1 ∧ G.card = k ∧
        ∀ x ∈ G, ∀ y ∈ G, x ≠ y → ρ < n (x - y)} := rfl

section PackingNormedSpace
variable [NormedSpace ℝ E]

private lemma exists_finset_net_closedBall_unit {n : E → ℝ} (hn : IsCompactSeminorm n)
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ F : Finset E, (F : Set E) ⊆ closedBall 0 1 ∧
      ∀ x ∈ closedBall 0 1, ∃ y ∈ F, n (x - y) ≤ ρ / 2 := by
  classical
  by_contra! hno
  let S : ℕ → {F : Finset E // (F : Set E) ⊆ closedBall 0 1} :=
    Nat.rec ⟨∅, by simp⟩ fun _ prev ↦
      let h := hno prev.1 prev.2
      ⟨insert h.choose prev.1, by
        rw [Finset.coe_insert]; exact insert_subset h.choose_spec.1 prev.2⟩
  let u : ℕ → E := fun k ↦ (hno (S k).1 (S k).2).choose
  have hu_in_S : ∀ {j k : ℕ}, j < k → u j ∈ (S k).1 := fun {j k} hjk ↦ by
    induction k, hjk using Nat.le_induction with
    | base => exact Finset.mem_insert_self (u j) (S j).1
    | succ _ _ ih => exact Finset.mem_insert_of_mem ih
  rcases hn.exists_subseq_cauchy (isBounded_closedBall.subset (range_subset_iff.mpr
    fun k ↦ (hno (S k).1 (S k).2).choose_spec.1)) with ⟨φ, hφ, hcauchy⟩
  rcases hcauchy (ρ / 2) (half_pos hρ) with ⟨N, hN⟩
  linarith [hN (N + 1) (Nat.le_succ N) N le_rfl,
    (hno (S (φ (N + 1))).1 (S (φ (N + 1))).2).choose_spec.2 (u (φ N))
      (hu_in_S (hφ (Nat.lt_succ_self N)))]

/-- For a compact seminorm `n` and `ρ > 0`, cardinalities of `ρ`-separated finite subsets of
`closedBall 0 1` are bounded above. -/
theorem bddAbove_seminormPackingNumber {n : E → ℝ} (hn : IsCompactSeminorm n) {ρ : ℝ}
    (hρ : 0 < ρ) :
    BddAbove {k : ℕ | ∃ G : Finset E, (G : Set E) ⊆ closedBall 0 1 ∧ G.card = k ∧
      ∀ x ∈ G, ∀ y ∈ G, x ≠ y → ρ < n (x - y)} := by
  classical
  rcases exists_finset_net_closedBall_unit hn hρ with ⟨F, _, hF_cov⟩
  refine ⟨F.card, ?_⟩; rintro k ⟨G, hG_sub, rfl, hG_sep⟩
  choose f hfF hf_le using fun (x : E) (hx : x ∈ G) ↦ hF_cov x (hG_sub hx)
  simpa using Fintype.card_le_of_injective (fun x : G ↦ (⟨f x.1 x.2, hfF x.1 x.2⟩ : F))
    fun x₁ x₂ heq ↦ by
      by_contra hne
      have hgt := hG_sep x₁.1 x₁.2 x₂.1 x₂.2 fun h ↦ hne (Subtype.ext h)
      have hfeq : f x₁.1 x₁.2 = f x₂.1 x₂.2 := congrArg Subtype.val heq
      have hsym : n (f x₁.1 x₁.2 - x₂.1) = n (x₂.1 - f x₂.1 x₂.2) := by
        rw [hfeq]; simpa [neg_sub] using hn.map_neg (x₂.1 - f x₂.1 x₂.2)
      linarith [hn.sub_triangle x₁.1 (f x₁.1 x₁.2) x₂.1, hf_le x₁.1 x₁.2, hf_le x₂.1 x₂.2]

/-- Lower bound `1 ≤ seminormPackingNumber n ρ` for a compact seminorm `n` and `ρ > 0`. -/
lemma one_le_seminormPackingNumber {n : E → ℝ} (hn : IsCompactSeminorm n) {ρ : ℝ} (hρ : 0 < ρ) :
    1 ≤ seminormPackingNumber n ρ :=
  le_csSup (bddAbove_seminormPackingNumber hn hρ)
    ⟨{0}, by simp, by simp, fun x hx y hy hxy ↦ by
      simp only [Finset.mem_singleton] at hx hy; exact absurd (hx.trans hy.symm) hxy⟩

/-- Positivity of `Dynamics.Semigroup.seminormPackingNumber` for `ρ > 0`. -/
lemma seminormPackingNumber_pos {n : E → ℝ} (hn : IsCompactSeminorm n) {ρ : ℝ} (hρ : 0 < ρ) :
    0 < seminormPackingNumber n ρ :=
  lt_of_lt_of_le Nat.zero_lt_one (one_le_seminormPackingNumber hn hρ)

/-- Covering lemma on the closed unit ball: for a compact seminorm `n` and `ρ > 0`,
`closedBall (0 : E) 1` is covered by `seminormPackingNumber n ρ` `n`-closed-balls of radius `ρ`. -/
theorem exists_cover_closedBall_unit_of_isCompactSeminorm {n : E → ℝ} (hn : IsCompactSeminorm n)
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ c : Fin (seminormPackingNumber n ρ) → E,
      (∀ i, c i ∈ closedBall 0 1) ∧ ∀ x ∈ closedBall 0 1, ∃ i, n (x - c i) ≤ ρ := by
  classical
  let S : Set ℕ := {k : ℕ | ∃ G : Finset E, (G : Set E) ⊆ closedBall 0 1 ∧ G.card = k ∧
    ∀ x ∈ G, ∀ y ∈ G, x ≠ y → ρ < n (x - y)}
  have hS_ne : S.Nonempty := ⟨1, {0}, by simp, by simp, fun x hx y hy hxy ↦ by
    simp only [Finset.mem_singleton] at hx hy; exact absurd (hx.trans hy.symm) hxy⟩
  have hmem : seminormPackingNumber n ρ ∈ S :=
    Nat.sSup_mem hS_ne (bddAbove_seminormPackingNumber hn hρ)
  rcases hmem with ⟨G, hG_sub, hG_card, hG_sep⟩
  let e := G.equivFin
  refine ⟨fun i ↦ (e.symm (Fin.cast hG_card.symm i)).1,
    fun i ↦ hG_sub (e.symm (Fin.cast hG_card.symm i)).2, fun x hx ↦ ?_⟩
  by_cases hxG : x ∈ G
  · exact ⟨Fin.cast hG_card (e ⟨x, hxG⟩), by simp [Fin.cast_cast, hn.map_zero, hρ.le]⟩
  · have h_not_sep : ¬ ∀ a ∈ insert x G, ∀ b ∈ insert x G, a ≠ b → ρ < n (a - b) := fun hsep ↦ by
      have hle : (insert x G).card ≤ seminormPackingNumber n ρ :=
        le_csSup (bddAbove_seminormPackingNumber hn hρ)
          ⟨insert x G, by simpa using insert_subset hx hG_sub, rfl, hsep⟩
      rw [Finset.card_insert_of_notMem hxG, hG_card] at hle; omega
    push Not at h_not_sep
    rcases h_not_sep with ⟨a, ha, b, hb, hab, hle⟩
    rcases Finset.mem_insert.mp ha with rfl | haG
    · exact ⟨Fin.cast hG_card (e ⟨b, (Finset.mem_insert.mp hb).resolve_left hab.symm⟩),
        by simpa [Fin.cast_cast] using hle⟩
    · rcases Finset.mem_insert.mp hb with rfl | hbG
      · refine ⟨Fin.cast hG_card (e ⟨a, haG⟩), ?_⟩
        have hsym : n (b - a) = n (a - b) := by simpa [neg_sub] using hn.map_neg (a - b)
        simpa [Fin.cast_cast, hsym] using hle
      · exact absurd (hG_sep a haG b hbG hab) (not_lt_of_ge hle)

/-- Scaled covering lemma: for `r > 0` and `ρ > 0`, `closedBall x₀ r` is covered by
`seminormPackingNumber n (ρ / r)` `n`-closed-balls of radius `ρ`. -/
theorem exists_cover_closedBall_of_isCompactSeminorm {n : E → ℝ} (hn : IsCompactSeminorm n)
    (x₀ : E) {r ρ : ℝ} (hr : 0 < r) (hρ : 0 < ρ) :
    ∃ c : Fin (seminormPackingNumber n (ρ / r)) → E,
      ∀ x ∈ closedBall x₀ r, ∃ i, n (x - c i) ≤ ρ := by
  rcases exists_cover_closedBall_unit_of_isCompactSeminorm hn (div_pos hρ hr) with ⟨c₀, _, hc₀_cov⟩
  refine ⟨fun i ↦ x₀ + r • c₀ i, fun x hx ↦ ?_⟩
  have hunit : r⁻¹ • (x - x₀) ∈ closedBall (0 : E) 1 := by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
    rw [mem_closedBall, dist_eq_norm] at hx; exact (inv_mul_le_one₀ hr).mpr hx
  rcases hc₀_cov (r⁻¹ • (x - x₀)) hunit with ⟨i, hi⟩
  refine ⟨i, ?_⟩
  have h_eq : x - (x₀ + r • c₀ i) = r • (r⁻¹ • (x - x₀) - c₀ i) := by
    rw [smul_sub, smul_inv_smul₀ hr.ne']; abel
  rw [h_eq, hn.map_smul, abs_of_pos hr]
  exact (mul_le_mul_of_nonneg_left hi hr.le).trans_eq (mul_div_cancel₀ ρ hr.ne')

end PackingNormedSpace

/-- Explicit compact-seminorm upper box-counting dimension bound
`log (seminormPackingNumber n ((1 - θ) / (4 * (c + 1) * max L 1))) / -log ((1 + θ) / 2)`. -/
noncomputable def compactSeminormDimBound (n : E → ℝ) (θ c L : ℝ) : ℝ :=
  Real.log (seminormPackingNumber n ((1 - θ) / (4 * (c + 1) * max L 1)) : ℝ) /
    -Real.log ((1 + θ) / 2)

/-- Function-level definitional equality for `Dynamics.Semigroup.compactSeminormDimBound`. -/
lemma compactSeminormDimBound_def :
    compactSeminormDimBound (E := E) = fun n θ c L ↦
      Real.log (seminormPackingNumber (E := E) n ((1 - θ) / (4 * (c + 1) * max L 1)) : ℝ) /
        -Real.log ((1 + θ) / 2) := rfl

/-- Pointwise formula for `Dynamics.Semigroup.compactSeminormDimBound`. -/
@[simp, grind =]
lemma compactSeminormDimBound_apply (n : E → ℝ) (θ c L : ℝ) :
    compactSeminormDimBound (E := E) n θ c L =
      Real.log (seminormPackingNumber (E := E) n ((1 - θ) / (4 * (c + 1) * max L 1)) : ℝ) /
        -Real.log ((1 + θ) / 2) := rfl

/-- Nonnegativity of `Dynamics.Semigroup.compactSeminormDimBound` for `θ ∈ [0, 1)` and `c ≥ 0`. -/
lemma compactSeminormDimBound_nonneg [NormedSpace ℝ E] {n : E → ℝ} (hn : IsCompactSeminorm n)
    {θ : ℝ} (hθ : θ ∈ Ico (0 : ℝ) 1) {c : ℝ} (hc : 0 ≤ c) (L : ℝ) :
    0 ≤ compactSeminormDimBound n θ c L := by
  have hM1 : (1 : ℝ) ≤ seminormPackingNumber n ((1 - θ) / (4 * (c + 1) * max L 1)) := by
    exact_mod_cast one_le_seminormPackingNumber hn (div_pos (sub_pos.mpr hθ.2) (by positivity))
  exact div_nonneg (Real.log_nonneg hM1)
    (neg_pos.mpr (Real.log_neg (by linarith [hθ.1]) (by linarith [hθ.2]))).le

end Packing

private lemma exists_hasDiamCover_rpow_of_mul_refine {E : Type*} [PseudoMetricSpace E]
    {K : Set E} (hK_bdd : IsBounded K) {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) {M : ℕ} (hM : 1 ≤ M)
    (href : ∀ r : ℝ, 0 < r → ∀ k : ℕ, HasDiamCover r K k → HasDiamCover (σ * r) K (k * M)) :
    ∃ C > 0, ∃ r₀ > 0, ∀ r : ℝ, 0 < r → r < r₀ → ∃ m : ℕ, HasDiamCover r K m ∧
      (m : ℝ) ≤ C * r ^ (-(Real.log (M : ℝ) / -Real.log σ)) := by
  have h_nlog_pos : 0 < -Real.log σ := neg_pos.mpr (Real.log_neg hσ0 hσ1)
  have hM_real : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hM_pos : (0 : ℝ) < (M : ℝ) := lt_of_lt_of_le zero_lt_one hM_real
  let s : ℝ := Real.log (M : ℝ) / -Real.log σ
  let R₀ : ℝ := diam K + 1
  have hR₀ : 0 < R₀ := by dsimp [R₀]; linarith [diam_nonneg (s := K)]
  have hpow : ∀ k : ℕ, HasDiamCover (σ ^ k * R₀) K (M ^ k) := fun k ↦ by
    induction k with
    | zero =>
      simp only [pow_zero, one_mul, hasDiamCover_iff]
      exact ⟨fun _ ↦ K, fun _ hx ↦ mem_iUnion.mpr ⟨0, hx⟩,
        fun _ ↦ ⟨hK_bdd, le_add_of_nonneg_right zero_le_one⟩⟩
    | succ k ih =>
      rw [show σ ^ (k + 1) * R₀ = σ * (σ ^ k * R₀) by ring, pow_succ]
      exact href (σ ^ k * R₀) (mul_pos (pow_pos hσ0 k) hR₀) (M ^ k) ih
  refine ⟨((M : ℝ) * R₀ ^ s), mul_pos hM_pos (Real.rpow_pos_of_pos hR₀ s), R₀, hR₀,
    fun r hr0 hrR₀ ↦ ?_⟩
  have h_ratio_pos : 0 < r / R₀ := div_pos hr0 hR₀
  let u : ℝ := -Real.log (r / R₀) / -Real.log σ
  have hu_pos : 0 < u :=
    div_pos (neg_pos.mpr (Real.log_neg h_ratio_pos ((div_lt_one hR₀).mpr hrR₀))) h_nlog_pos
  let k : ℕ := ⌊u⌋₊ + 1
  have hu_lt_k : u < (k : ℝ) := by simpa [k] using Nat.lt_floor_add_one u
  have hk_le_u : (k : ℝ) ≤ u + 1 := by simpa [k] using Nat.floor_le hu_pos.le
  have h_scale_le : σ ^ k * R₀ ≤ r := by
    have h1 : -Real.log (r / R₀) < (k : ℝ) * -Real.log σ := (div_lt_iff₀ h_nlog_pos).mp hu_lt_k
    have h_pow_lt : σ ^ k < r / R₀ := by
      rw [← Real.exp_log (pow_pos hσ0 k), ← Real.exp_log h_ratio_pos]
      exact Real.exp_lt_exp.mpr (by rw [Real.log_pow]; linarith)
    exact ((lt_div_iff₀ hR₀).mp h_pow_lt).le
  refine ⟨M ^ k, (hpow k).mono_scale h_scale_le, ?_⟩
  calc ((M ^ k : ℕ) : ℝ) = (M : ℝ) ^ k := Nat.cast_pow M k
    _ = Real.exp ((k : ℝ) * Real.log (M : ℝ)) := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos hM_pos, mul_comm]
    _ ≤ Real.exp ((u + 1) * Real.log (M : ℝ)) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hk_le_u (Real.log_nonneg hM_real))
    _ = ((M : ℝ) * R₀ ^ s) * r ^ (-s) := by
        have h_exp : (u + 1) * Real.log (M : ℝ) =
            Real.log (M : ℝ) + Real.log R₀ * s + Real.log r * (-s) := by
          dsimp [u, s]; rw [Real.log_div hr0.ne' hR₀.ne']; field_simp [h_nlog_pos.ne']; ring
        rw [h_exp, Real.exp_add, Real.exp_add, Real.exp_log hM_pos,
          ← Real.rpow_def_of_pos hR₀, ← Real.rpow_def_of_pos hr0]

/-- General **Lipschitz-pullback compact-seminorm squeezing**: diameter-`r` covers refine to
diameter-`((1 + θ) / 2) * r` covers under `dist (S_star x) (S_star y) ≤ θ * dist x y + c *
n (Φ x - Φ y)`. -/
lemma hasDiamCover_mul_of_lipschitz_compactSeminorm_squeezing {E E' : Type*}
    [PseudoMetricSpace E] [SeminormedAddCommGroup E'] [NormedSpace ℝ E']
    {K : Set E} {S_star : E → E} (hK_sub : K ⊆ S_star '' K) {Φ : E → E'} {n : E' → ℝ}
    (hn : IsCompactSeminorm n) {L θ c : ℝ} (hθ : θ ∈ Ico (0 : ℝ) 1) (hc : 0 ≤ c)
    (hΦ : ∀ x ∈ K, ∀ y ∈ K, ‖Φ x - Φ y‖ ≤ L * dist x y)
    (h_sqz : ∀ x ∈ K, ∀ y ∈ K, dist (S_star x) (S_star y) ≤ θ * dist x y + c * n (Φ x - Φ y))
    {r : ℝ} (hr : 0 < r) {k : ℕ} (hk : HasDiamCover r K k) :
    HasDiamCover (((1 + θ) / 2) * r) K
      (k * seminormPackingNumber n ((1 - θ) / (4 * (c + 1) * max L 1))) := by
  classical
  rcases hasDiamCover_iff.mp hk with ⟨U, hU, hdiam⟩
  let L₀ : ℝ := max L 1
  have hL₀ : 0 < L₀ := lt_of_lt_of_le zero_lt_one (le_max_right L 1)
  let ρ : ℝ := ((1 - θ) / (4 * (c + 1))) * r
  have hρ : 0 < ρ := mul_pos (div_pos (sub_pos.mpr hθ.2) (by positivity)) hr
  let M : ℕ := seminormPackingNumber n ((1 - θ) / (4 * (c + 1) * L₀))
  have hM_eq : (1 - θ) / (4 * (c + 1) * L₀) = ρ / (L₀ * r) := by
    dsimp [ρ]; field_simp [hr.ne', hL₀.ne']
  have hW_ex : ∀ i : Fin k, ∃ W : Fin M → Set E',
      Φ '' (U i ∩ K) ⊆ ⋃ j, W j ∧ ∀ j, ∀ u ∈ W j, ∀ v ∈ W j, n (u - v) ≤ 2 * ρ := fun i ↦ by
    rcases (U i ∩ K).eq_empty_or_nonempty with h_emp | ⟨z₀, hz₀U, hz₀K⟩
    · exact ⟨fun _ ↦ ∅, by simp [h_emp], fun _ _ h ↦ False.elim h⟩
    · have h_sub_ball : Φ '' (U i ∩ K) ⊆ closedBall (Φ z₀) (L₀ * r) := by
        rintro _ ⟨z, ⟨hzU, hzK⟩, rfl⟩; rw [mem_closedBall, dist_eq_norm]
        exact (hΦ z hzK z₀ hz₀K).trans (mul_le_mul (le_max_left L 1)
          ((dist_le_diam_of_mem (hdiam i).1 hzU hz₀U).trans (hdiam i).2) dist_nonneg hL₀.le)
      rcases exists_cover_closedBall_of_isCompactSeminorm hn (Φ z₀) (mul_pos hL₀ hr) hρ with
        ⟨ctr, hctr⟩
      let hM_cast : M = seminormPackingNumber n (ρ / (L₀ * r)) :=
        congrArg (seminormPackingNumber n) hM_eq
      refine ⟨fun j ↦ {y : E' | n (y - ctr (Fin.cast hM_cast j)) ≤ ρ}, fun y hy ↦ ?_,
        fun j u hu v hv ↦ ?_⟩
      · rcases hctr y (h_sub_ball hy) with ⟨j₀, hj₀⟩
        exact mem_iUnion.mpr ⟨Fin.cast hM_cast.symm j₀, by simpa using hj₀⟩
      · have hsym : n (ctr (Fin.cast hM_cast j) - v) = n (v - ctr (Fin.cast hM_cast j)) := by
          simpa [neg_sub] using hn.map_neg (v - ctr (Fin.cast hM_cast j))
        linarith [hn.sub_triangle u (ctr (Fin.cast hM_cast j)) v,
          show n (u - ctr (Fin.cast hM_cast j)) ≤ ρ from hu,
          show n (v - ctr (Fin.cast hM_cast j)) ≤ ρ from hv]
  choose W hW_cov hW_diam using hW_ex
  let Q : Fin (k * M) → Set E := fun p ↦
    let ij := finProdFinEquiv.symm p
    S_star '' {z : E | z ∈ U ij.1 ∩ K ∧ Φ z ∈ W ij.1 ij.2}
  rw [hasDiamCover_iff]
  refine ⟨Q, fun y hy ↦ ?_, fun p ↦ ?_⟩
  · rcases hK_sub hy with ⟨z, hzK, rfl⟩
    rcases mem_iUnion.mp (hU hzK) with ⟨i, hzU⟩
    rcases mem_iUnion.mp (hW_cov i ⟨z, ⟨hzU, hzK⟩, rfl⟩) with ⟨j, hΦz⟩
    refine mem_iUnion.mpr ⟨finProdFinEquiv (i, j), ?_⟩
    simp only [Q, Equiv.symm_apply_apply]; exact ⟨z, ⟨⟨hzU, hzK⟩, hΦz⟩, rfl⟩
  · let ij := finProdFinEquiv.symm p
    have h_dist : ∀ a ∈ Q p, ∀ b ∈ Q p, dist a b ≤ ((1 + θ) / 2) * r := by
      rintro _ ⟨z₁, ⟨⟨hz₁U, hz₁K⟩, hΦ₁⟩, rfl⟩ _ ⟨z₂, ⟨⟨hz₂U, hz₂K⟩, hΦ₂⟩, rfl⟩
      have hd₁₂ : dist z₁ z₂ ≤ r :=
        (dist_le_diam_of_mem (hdiam ij.1).1 hz₁U hz₂U).trans (hdiam ij.1).2
      have hc_bound : c * n (Φ z₁ - Φ z₂) ≤ ((1 - θ) / 2) * r := by
        calc c * n (Φ z₁ - Φ z₂) ≤ c * (2 * ρ) :=
              mul_le_mul_of_nonneg_left (hW_diam ij.1 ij.2 _ hΦ₁ _ hΦ₂) hc
          _ = (c / (c + 1)) * (((1 - θ) / 2) * r) := by
              dsimp [ρ]; field_simp [show c + 1 ≠ 0 by positivity]; ring
          _ ≤ 1 * (((1 - θ) / 2) * r) := mul_le_mul_of_nonneg_right
              ((div_le_one (by positivity)).mpr (by linarith))
              (mul_nonneg (div_nonneg (sub_nonneg.mpr hθ.2.le) (by norm_num)) hr.le)
          _ = ((1 - θ) / 2) * r := one_mul _
      linarith [h_sqz z₁ hz₁K z₂ hz₂K, mul_le_mul_of_nonneg_left hd₁₂ hθ.1]
    exact ⟨isBounded_iff.mpr ⟨((1 + θ) / 2) * r, h_dist⟩,
      diam_le_of_forall_dist_le (mul_nonneg (by linarith [hθ.1]) hr.le) h_dist⟩

private lemma exists_hasDiamCover_rpow_of_lipschitz_compactSeminorm_squeezing {E E' : Type*}
    [PseudoMetricSpace E] [SeminormedAddCommGroup E'] [NormedSpace ℝ E']
    {K : Set E} (hK_bdd : IsBounded K) {S_star : E → E} (hK_sub : K ⊆ S_star '' K)
    {Φ : E → E'} {n : E' → ℝ} (hn : IsCompactSeminorm n) {L θ c : ℝ}
    (hθ : θ ∈ Ico (0 : ℝ) 1) (hc : 0 ≤ c) (hΦ : ∀ x ∈ K, ∀ y ∈ K, ‖Φ x - Φ y‖ ≤ L * dist x y)
    (h_sqz : ∀ x ∈ K, ∀ y ∈ K, dist (S_star x) (S_star y) ≤ θ * dist x y + c * n (Φ x - Φ y)) :
    ∃ C > 0, ∃ r₀ > 0, ∀ r : ℝ, 0 < r → r < r₀ → ∃ m : ℕ, HasDiamCover r K m ∧
      (m : ℝ) ≤ C * r ^ (-compactSeminormDimBound n θ c L) :=
  exists_hasDiamCover_rpow_of_mul_refine hK_bdd (by linarith [hθ.1]) (by linarith [hθ.2])
    (one_le_seminormPackingNumber hn (div_pos (sub_pos.mpr hθ.2) (by positivity)))
    fun _ hr _ hk ↦ hasDiamCover_mul_of_lipschitz_compactSeminorm_squeezing hK_sub hn hθ hc hΦ
      h_sqz hr hk

/-- **Lipschitz-pullback compact-seminorm squeezing**: `eUpperBoxDim` bound. -/
theorem eUpperBoxDim_le_of_lipschitz_compactSeminorm_squeezing {E E' : Type*}
    [PseudoMetricSpace E] [SeminormedAddCommGroup E'] [NormedSpace ℝ E']
    {K : Set E} (hK_bdd : IsBounded K) {S_star : E → E} (hK_sub : K ⊆ S_star '' K)
    {Φ : E → E'} {n : E' → ℝ} (hn : IsCompactSeminorm n) {L θ c : ℝ}
    (hθ : θ ∈ Ico (0 : ℝ) 1) (hc : 0 ≤ c) (hΦ : ∀ x ∈ K, ∀ y ∈ K, ‖Φ x - Φ y‖ ≤ L * dist x y)
    (h_sqz : ∀ x ∈ K, ∀ y ∈ K, dist (S_star x) (S_star y) ≤ θ * dist x y + c * n (Φ x - Φ y)) :
    eUpperBoxDim K ≤ (compactSeminormDimBound n θ c L : EReal) := by
  rcases exists_hasDiamCover_rpow_of_lipschitz_compactSeminorm_squeezing hK_bdd hK_sub hn hθ hc hΦ
    h_sqz with ⟨C, hC, r₀, hr₀, h_cov⟩
  exact eUpperBoxDim_le_of_hasDiamCover_rpow hC (compactSeminormDimBound_nonneg hn hθ hc L) hr₀
    h_cov

/-- **Lipschitz-pullback compact-seminorm squeezing**: `Metric.HasFiniteUpperBoxDim`. -/
theorem hasFiniteUpperBoxDim_of_lipschitz_compactSeminorm_squeezing {E E' : Type*}
    [PseudoMetricSpace E] [SeminormedAddCommGroup E'] [NormedSpace ℝ E']
    {K : Set E} (hK : IsCompact K) {S_star : E → E} (hK_sub : K ⊆ S_star '' K)
    {Φ : E → E'} {n : E' → ℝ} (hn : IsCompactSeminorm n) {L θ c : ℝ}
    (hθ : θ ∈ Ico (0 : ℝ) 1) (hc : 0 ≤ c) (hΦ : ∀ x ∈ K, ∀ y ∈ K, ‖Φ x - Φ y‖ ≤ L * dist x y)
    (h_sqz : ∀ x ∈ K, ∀ y ∈ K, dist (S_star x) (S_star y) ≤ θ * dist x y + c * n (Φ x - Φ y)) :
    HasFiniteUpperBoxDim K :=
  ⟨hK.totallyBounded, (eUpperBoxDim_le_of_lipschitz_compactSeminorm_squeezing hK.isBounded hK_sub
    hn hθ hc hΦ h_sqz).trans_lt (EReal.coe_lt_top _)⟩

/-- **Lipschitz-pullback compact-seminorm squeezing**: `Metric.realUpperBoxDim` bound. -/
theorem realUpperBoxDim_le_of_lipschitz_compactSeminorm_squeezing {E E' : Type*}
    [PseudoMetricSpace E] [SeminormedAddCommGroup E'] [NormedSpace ℝ E']
    {K : Set E} (hK_bdd : IsBounded K) {S_star : E → E} (hK_sub : K ⊆ S_star '' K)
    {Φ : E → E'} {n : E' → ℝ} (hn : IsCompactSeminorm n) {L θ c : ℝ}
    (hθ : θ ∈ Ico (0 : ℝ) 1) (hc : 0 ≤ c) (hΦ : ∀ x ∈ K, ∀ y ∈ K, ‖Φ x - Φ y‖ ≤ L * dist x y)
    (h_sqz : ∀ x ∈ K, ∀ y ∈ K, dist (S_star x) (S_star y) ≤ θ * dist x y + c * n (Φ x - Φ y)) :
    realUpperBoxDim K ≤ compactSeminormDimBound n θ c L := by
  rcases exists_hasDiamCover_rpow_of_lipschitz_compactSeminorm_squeezing hK_bdd hK_sub hn hθ hc hΦ
    h_sqz with ⟨C, hC, r₀, hr₀, h_cov⟩
  exact realUpperBoxDim_le_of_hasDiamCover_rpow hC (compactSeminormDimBound_nonneg hn hθ hc L) hr₀
    h_cov

section NormedSqueezing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **One-sided compact-seminorm squeezing**: if `K ⊆ S_star '' K` is compact in a real normed
space `E` and `‖S_star x - S_star y‖ ≤ θ * ‖x - y‖ + c * n (x - y)` on `K` for a compact
seminorm `n`, `θ ∈ [0, 1)`, and `c ≥ 0`, then `Metric.HasFiniteUpperBoxDim K`. -/
theorem hasFiniteUpperBoxDim_of_compactSeminorm_squeezing {K : Set E} (hK : IsCompact K)
    {S_star : E → E} (hK_sub : K ⊆ S_star '' K) {n : E → ℝ} (hn : IsCompactSeminorm n)
    {θ c : ℝ} (hθ : θ ∈ Ico (0 : ℝ) 1) (hc : 0 ≤ c)
    (h_sqz : ∀ x ∈ K, ∀ y ∈ K, ‖S_star x - S_star y‖ ≤ θ * ‖x - y‖ + c * n (x - y)) :
    HasFiniteUpperBoxDim K :=
  hasFiniteUpperBoxDim_of_lipschitz_compactSeminorm_squeezing hK hK_sub hn hθ hc (L := 1)
    (fun _ _ _ _ ↦ by simpa [dist_eq_norm] using le_rfl)
    fun x hx y hy ↦ by simpa only [dist_eq_norm] using h_sqz x hx y hy

/-- Explicit upper box-counting dimension bound for one-sided compact-seminorm squeezing. -/
theorem realUpperBoxDim_le_of_compactSeminorm_squeezing {K : Set E} (hK : IsCompact K)
    {S_star : E → E} (hK_sub : K ⊆ S_star '' K) {n : E → ℝ} (hn : IsCompactSeminorm n)
    {θ c : ℝ} (hθ : θ ∈ Ico (0 : ℝ) 1) (hc : 0 ≤ c)
    (h_sqz : ∀ x ∈ K, ∀ y ∈ K, ‖S_star x - S_star y‖ ≤ θ * ‖x - y‖ + c * n (x - y)) :
    realUpperBoxDim K ≤ compactSeminormDimBound n θ c 1 :=
  realUpperBoxDim_le_of_lipschitz_compactSeminorm_squeezing hK.isBounded hK_sub hn hθ hc (L := 1)
    (fun _ _ _ _ ↦ by simpa [dist_eq_norm] using le_rfl)
    fun x hx y hy ↦ by simpa only [dist_eq_norm] using h_sqz x hx y hy

end NormedSqueezing

private lemma isCompactSeminorm_prod_add {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {n : E → ℝ} (hn : IsCompactSeminorm n) :
    IsCompactSeminorm (fun p : E × E ↦ n p.1 + n p.2) := by
  have h1 : IsCompactSeminorm (fun p : E × E ↦ n p.1) :=
    ⟨hn.map_zero, fun p ↦ hn.nonneg p.1, fun c p ↦ hn.map_smul c p.1,
      fun p q ↦ hn.triangle p.1 q.1, fun u hu ↦ by
        rcases hu.subset_closedBall 0 with ⟨R, hR⟩
        exact hn.exists_subseq_cauchy (isBounded_iff_forall_norm_le.mpr ⟨R, by
          rintro _ ⟨k, rfl⟩
          exact (le_max_left _ _).trans (mem_closedBall_zero_iff.mp (hR (mem_range_self k)))⟩)⟩
  have h2 : IsCompactSeminorm (fun p : E × E ↦ n p.2) :=
    ⟨hn.map_zero, fun p ↦ hn.nonneg p.2, fun c p ↦ hn.map_smul c p.2,
      fun p q ↦ hn.triangle p.2 q.2, fun u hu ↦ by
        rcases hu.subset_closedBall 0 with ⟨R, hR⟩
        exact hn.exists_subseq_cauchy (isBounded_iff_forall_norm_le.mpr ⟨R, by
          rintro _ ⟨k, rfl⟩
          exact (le_max_right _ _).trans (mem_closedBall_zero_iff.mp (hR (mem_range_self k)))⟩)⟩
  exact h1.add h2

/-- Explicit upper box-counting dimension bound for two-sided compact-seminorm squeezing. -/
noncomputable def twoSidedCompactSeminormDimBound {E : Type*} [SeminormedAddCommGroup E]
    (n : E → ℝ) (θ c L : ℝ) : ℝ :=
  compactSeminormDimBound (fun p : E × E ↦ n p.1 + n p.2) θ c (max 1 L)

/-- Definitional equality for `Dynamics.Semigroup.twoSidedCompactSeminormDimBound`. -/
lemma twoSidedCompactSeminormDimBound_def {E : Type*} [SeminormedAddCommGroup E] :
    twoSidedCompactSeminormDimBound (E := E) = fun n θ c L ↦
      compactSeminormDimBound (fun p : E × E ↦ n p.1 + n p.2) θ c (max 1 L) := rfl

/-- Pointwise formula for `Dynamics.Semigroup.twoSidedCompactSeminormDimBound`. -/
@[simp, grind =]
lemma twoSidedCompactSeminormDimBound_apply {E : Type*} [SeminormedAddCommGroup E]
    (n : E → ℝ) (θ c L : ℝ) :
    twoSidedCompactSeminormDimBound n θ c L =
      compactSeminormDimBound (fun p : E × E ↦ n p.1 + n p.2) θ c (max 1 L) := rfl

/-- Nonnegativity of `Dynamics.Semigroup.twoSidedCompactSeminormDimBound`. -/
lemma twoSidedCompactSeminormDimBound_nonneg {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {n : E → ℝ} (hn : IsCompactSeminorm n) {θ : ℝ} (hθ : θ ∈ Ico (0 : ℝ) 1)
    {c : ℝ} (hc : 0 ≤ c) (L : ℝ) :
    0 ≤ twoSidedCompactSeminormDimBound n θ c L :=
  compactSeminormDimBound_nonneg (isCompactSeminorm_prod_add hn) hθ hc (max 1 L)

section TwoSidedNormed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedSpace ℝ E] in
private lemma prod_id_lipschitz {K : Set E} {S_star : E → E} {L : ℝ}
    (h_lip : ∀ x ∈ K, ∀ y ∈ K, ‖S_star x - S_star y‖ ≤ L * ‖x - y‖) :
    ∀ x ∈ K, ∀ y ∈ K, ‖((x, S_star x) : E × E) - (y, S_star y)‖ ≤ max 1 L * dist x y := by
  intro x hx y hy; rw [Prod.norm_mk, dist_eq_norm]
  exact max_le (by simpa using mul_le_mul_of_nonneg_right (le_max_left 1 L) (norm_nonneg (x - y)))
    ((h_lip x hx y hy).trans (mul_le_mul_of_nonneg_right (le_max_right 1 L) (norm_nonneg (x - y))))

/-- **Two-sided compact-seminorm squeezing**: if `K ⊆ S_star '' K` is compact, `S_star` is
`L`-Lipschitz on `K`, `n` is a compact seminorm on `E`, `θ ∈ [0, 1)`, `c ≥ 0`, and
`‖S_star x - S_star y‖ ≤ θ * ‖x - y‖ + c * (n (x - y) + n (S_star x - S_star y))` on `K`, then
`Metric.HasFiniteUpperBoxDim K`. -/
theorem hasFiniteUpperBoxDim_of_twoSided_compactSeminorm_squeezing {K : Set E} (hK : IsCompact K)
    {S_star : E → E} (hK_sub : K ⊆ S_star '' K) {n : E → ℝ} (hn : IsCompactSeminorm n)
    {L θ c : ℝ} (hθ : θ ∈ Ico (0 : ℝ) 1) (hc : 0 ≤ c)
    (h_lip : ∀ x ∈ K, ∀ y ∈ K, ‖S_star x - S_star y‖ ≤ L * ‖x - y‖)
    (h_sqz : ∀ x ∈ K, ∀ y ∈ K,
      ‖S_star x - S_star y‖ ≤ θ * ‖x - y‖ + c * (n (x - y) + n (S_star x - S_star y))) :
    HasFiniteUpperBoxDim K :=
  hasFiniteUpperBoxDim_of_lipschitz_compactSeminorm_squeezing hK hK_sub
    (isCompactSeminorm_prod_add hn) hθ hc (prod_id_lipschitz h_lip)
    fun x hx y hy ↦ by simpa [dist_eq_norm] using h_sqz x hx y hy

/-- Explicit upper box-counting dimension bound for two-sided compact-seminorm squeezing. -/
theorem realUpperBoxDim_le_of_twoSided_compactSeminorm_squeezing {K : Set E} (hK : IsCompact K)
    {S_star : E → E} (hK_sub : K ⊆ S_star '' K) {n : E → ℝ} (hn : IsCompactSeminorm n)
    {L θ c : ℝ} (hθ : θ ∈ Ico (0 : ℝ) 1) (hc : 0 ≤ c)
    (h_lip : ∀ x ∈ K, ∀ y ∈ K, ‖S_star x - S_star y‖ ≤ L * ‖x - y‖)
    (h_sqz : ∀ x ∈ K, ∀ y ∈ K,
      ‖S_star x - S_star y‖ ≤ θ * ‖x - y‖ + c * (n (x - y) + n (S_star x - S_star y))) :
    realUpperBoxDim K ≤ twoSidedCompactSeminormDimBound n θ c L :=
  realUpperBoxDim_le_of_lipschitz_compactSeminorm_squeezing hK.isBounded hK_sub
    (isCompactSeminorm_prod_add hn) hθ hc (prod_id_lipschitz h_lip)
    fun x hx y hy ↦ by simpa [dist_eq_norm] using h_sqz x hx y hy

private lemma sq_twoSided_squeezing_to_linear {n : E → ℝ} (hn : IsCompactSeminorm n)
    {θ₂ c₂ : ℝ} (hθ₂ : 0 ≤ θ₂) (hc₂ : 0 ≤ c₂) {a b : E}
    (h_sq : ‖a‖ ^ 2 ≤ θ₂ * ‖b‖ ^ 2 + c₂ * (n b ^ 2 + n a ^ 2)) :
    ‖a‖ ≤ Real.sqrt θ₂ * ‖b‖ + Real.sqrt c₂ * (n b + n a) := by
  have hnn1 : 0 ≤ Real.sqrt θ₂ * ‖b‖ := mul_nonneg (Real.sqrt_nonneg θ₂) (norm_nonneg b)
  have hnn2 : 0 ≤ Real.sqrt c₂ * (n b + n a) :=
    mul_nonneg (Real.sqrt_nonneg c₂) (add_nonneg (hn.nonneg b) (hn.nonneg a))
  have hc_sq : c₂ * (n b ^ 2 + n a ^ 2) ≤ (Real.sqrt c₂ * (n b + n a)) ^ 2 := by
    calc c₂ * (n b ^ 2 + n a ^ 2)
        = Real.sqrt c₂ ^ 2 * (n b ^ 2 + n a ^ 2) := by rw [Real.sq_sqrt hc₂]
      _ ≤ Real.sqrt c₂ ^ 2 * (n b + n a) ^ 2 :=
        mul_le_mul_of_nonneg_left (by nlinarith [hn.nonneg b, hn.nonneg a]) (sq_nonneg _)
      _ = (Real.sqrt c₂ * (n b + n a)) ^ 2 := by ring
  have h1 : ‖a‖ ^ 2 ≤ (Real.sqrt θ₂ * ‖b‖ + Real.sqrt c₂ * (n b + n a)) ^ 2 := by
    calc ‖a‖ ^ 2 ≤ θ₂ * ‖b‖ ^ 2 + c₂ * (n b ^ 2 + n a ^ 2) := h_sq
      _ = (Real.sqrt θ₂ * ‖b‖) ^ 2 + c₂ * (n b ^ 2 + n a ^ 2) := by rw [mul_pow, Real.sq_sqrt hθ₂]
      _ ≤ (Real.sqrt θ₂ * ‖b‖) ^ 2 + (Real.sqrt c₂ * (n b + n a)) ^ 2 := by linarith
      _ ≤ (Real.sqrt θ₂ * ‖b‖ + Real.sqrt c₂ * (n b + n a)) ^ 2 := by
        nlinarith [mul_nonneg hnn1 hnn2]
  exact (le_abs_self _).trans ((sq_le_sq.mp h1).trans_eq (abs_of_nonneg (add_nonneg hnn1 hnn2)))

/-- **Squared two-sided compact-seminorm squeezing**: squared version of
`hasFiniteUpperBoxDim_of_twoSided_compactSeminorm_squeezing`. -/
theorem hasFiniteUpperBoxDim_of_sq_twoSided_compactSeminorm_squeezing {K : Set E} (hK : IsCompact K)
    {S_star : E → E} (hK_sub : K ⊆ S_star '' K) {n : E → ℝ} (hn : IsCompactSeminorm n)
    {L θ₂ c₂ : ℝ} (hθ₂ : θ₂ ∈ Ico (0 : ℝ) 1) (hc₂ : 0 ≤ c₂)
    (h_lip : ∀ x ∈ K, ∀ y ∈ K, ‖S_star x - S_star y‖ ≤ L * ‖x - y‖)
    (h_sqz : ∀ x ∈ K, ∀ y ∈ K, ‖S_star x - S_star y‖ ^ 2 ≤
      θ₂ * ‖x - y‖ ^ 2 + c₂ * (n (x - y) ^ 2 + n (S_star x - S_star y) ^ 2)) :
    HasFiniteUpperBoxDim K :=
  hasFiniteUpperBoxDim_of_twoSided_compactSeminorm_squeezing hK hK_sub hn
    ⟨Real.sqrt_nonneg θ₂, (Real.sqrt_lt' zero_lt_one).mpr (by simpa using hθ₂.2)⟩
    (Real.sqrt_nonneg c₂) h_lip fun x hx y hy ↦
      sq_twoSided_squeezing_to_linear hn hθ₂.1 hc₂ (h_sqz x hx y hy)

/-- Explicit upper box-counting dimension bound for squared two-sided compact-seminorm squeezing. -/
theorem realUpperBoxDim_le_of_sq_twoSided_compactSeminorm_squeezing {K : Set E} (hK : IsCompact K)
    {S_star : E → E} (hK_sub : K ⊆ S_star '' K) {n : E → ℝ} (hn : IsCompactSeminorm n)
    {L θ₂ c₂ : ℝ} (hθ₂ : θ₂ ∈ Ico (0 : ℝ) 1) (hc₂ : 0 ≤ c₂)
    (h_lip : ∀ x ∈ K, ∀ y ∈ K, ‖S_star x - S_star y‖ ≤ L * ‖x - y‖)
    (h_sqz : ∀ x ∈ K, ∀ y ∈ K, ‖S_star x - S_star y‖ ^ 2 ≤
      θ₂ * ‖x - y‖ ^ 2 + c₂ * (n (x - y) ^ 2 + n (S_star x - S_star y) ^ 2)) :
    realUpperBoxDim K ≤ twoSidedCompactSeminormDimBound n (Real.sqrt θ₂) (Real.sqrt c₂) L :=
  realUpperBoxDim_le_of_twoSided_compactSeminorm_squeezing hK hK_sub hn
    ⟨Real.sqrt_nonneg θ₂, (Real.sqrt_lt' zero_lt_one).mpr (by simpa using hθ₂.2)⟩
    (Real.sqrt_nonneg c₂) h_lip fun x hx y hy ↦
      sq_twoSided_squeezing_to_linear hn hθ₂.1 hc₂ (h_sqz x hx y hy)

end TwoSidedNormed

end CompactSeminormSqueezing

/-! ### Lifted trajectory Banach space for second-order dynamics -/

section SecondOrderStabilizability
open Set Metric Bornology Topology Filter MeasureTheory

private lemma continuous_snd_projIcc {V H : Type*} [NormedAddCommGroup V] [NormedAddCommGroup H]
    {T : ℝ} (hT : 0 ≤ T) (w : C(Icc (0 : ℝ) T, WithLp 2 (V × H))) :
    Continuous (fun τ : ℝ ↦ (w (projIcc 0 T hT τ)).snd) :=
  (WithLp.continuous_snd (p := 2) (α := V) (β := H)).comp (w.continuous.comp continuous_projIcc)

variable {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup H]
  [NormedSpace ℝ H]

/-- Closed linear subspace of `C(Set.Icc (0 : ℝ) T, WithLp 2 (V × H))` consisting of continuous
paths `(u, v)` satisfying `J (u t) = J (u 0) + ∫ τ in 0..t, v τ` for all `t ∈ [0, T]`. -/
def SecondOrderPathSpace (J : V →L[ℝ] H) {T : ℝ} (hT : 0 ≤ T) :
    Submodule ℝ C(Icc (0 : ℝ) T, WithLp 2 (V × H)) where
  carrier := {w | ∀ t : Icc (0 : ℝ) T,
    J (w t).fst = J (w ⟨0, left_mem_Icc.mpr hT⟩).fst +
      ∫ τ in (0 : ℝ)..(t : ℝ), (w (projIcc 0 T hT τ)).snd}
  zero_mem' := fun _ ↦ by simp
  add_mem' := fun {w₁ w₂} hw₁ hw₂ t ↦ by
    simp only [ContinuousMap.add_apply, WithLp.add_fst, WithLp.add_snd, map_add]
    rw [intervalIntegral.integral_add ((continuous_snd_projIcc hT w₁).intervalIntegrable 0 t)
      ((continuous_snd_projIcc hT w₂).intervalIntegrable 0 t), hw₁ t, hw₂ t]; abel
  smul_mem' := fun c {w} hw t ↦ by
    simp only [ContinuousMap.smul_apply, WithLp.smul_fst, WithLp.smul_snd,
      J.map_smul, intervalIntegral.integral_smul, hw t, smul_add]

/-- Membership characterization of `Dynamics.Semigroup.SecondOrderPathSpace`. -/
@[simp, grind =]
lemma mem_secondOrderPathSpace_iff (J : V →L[ℝ] H) {T : ℝ} (hT : 0 ≤ T)
    (w : C(Icc (0 : ℝ) T, WithLp 2 (V × H))) :
    w ∈ SecondOrderPathSpace J hT ↔ ∀ t : Icc (0 : ℝ) T,
      J (w t).fst = J (w ⟨0, left_mem_Icc.mpr hT⟩).fst +
        ∫ τ in (0 : ℝ)..(t : ℝ), (w (projIcc 0 T hT τ)).snd := Iff.rfl

/-- `Dynamics.Semigroup.SecondOrderPathSpace` is closed in `C(Icc (0 : ℝ) T, WithLp 2 (V × H))`. -/
theorem isClosed_secondOrderPathSpace (J : V →L[ℝ] H) {T : ℝ} (hT : 0 ≤ T) :
    IsClosed (SecondOrderPathSpace J hT : Set C(Icc (0 : ℝ) T, WithLp 2 (V × H))) := by
  rw [show (SecondOrderPathSpace J hT : Set C(Icc (0 : ℝ) T, WithLp 2 (V × H))) =
      ⋂ t : Icc (0 : ℝ) T, {w | J (w t).fst = J (w ⟨0, left_mem_Icc.mpr hT⟩).fst +
        ∫ τ in (0 : ℝ)..(t : ℝ), (w (projIcc 0 T hT τ)).snd} by ext; simp]
  have h_ev : ∀ s : Icc (0 : ℝ) T,
      Continuous (fun w : C(Icc (0 : ℝ) T, WithLp 2 (V × H)) ↦ J (w s).fst) := fun s ↦
    J.continuous.comp ((WithLp.continuous_fst (p := 2) (α := V) (β := H)).comp
      (continuous_eval_const s))
  refine isClosed_iInter fun t ↦ isClosed_eq (h_ev t) ((h_ev ⟨0, left_mem_Icc.mpr hT⟩).add ?_)
  refine continuous_iff_continuousAt.mpr fun w ↦ Metric.continuousAt_iff.mpr fun ε hε ↦
    ⟨ε / (T + 1), by positivity, fun w' hw' ↦ ?_⟩
  rw [dist_eq_norm] at hw' ⊢
  rw [← intervalIntegral.integral_sub ((continuous_snd_projIcc hT w').intervalIntegrable 0 t)
    ((continuous_snd_projIcc hT w).intervalIntegrable 0 t)]
  have h_int : ‖∫ τ in (0 : ℝ)..(t : ℝ),
      ((w' (projIcc 0 T hT τ)).snd - (w (projIcc 0 T hT τ)).snd)‖ ≤ ‖w' - w‖ * |(t : ℝ) - 0| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun τ _ ↦
      (WithLp.norm_snd_le (α := V) ((w' - w) _)).trans ((w' - w).norm_coe_le_norm _)
  have ht_le : |(t : ℝ) - 0| ≤ T := by simpa [sub_zero, abs_of_nonneg t.2.1] using t.2.2
  have h1 : ‖w' - w‖ * |(t : ℝ) - 0| ≤ (ε / (T + 1)) * T :=
    (mul_le_mul_of_nonneg_left ht_le (norm_nonneg _)).trans (mul_le_mul_of_nonneg_right hw'.le hT)
  have h2 : (ε / (T + 1)) * T < ε := by
    calc (ε / (T + 1)) * T = (T / (T + 1)) * ε := by ring
      _ < 1 * ε := mul_lt_mul_of_pos_right ((div_lt_one (by positivity)).mpr (by linarith)) hε
      _ = ε := one_mul ε
  exact h_int.trans_lt (h1.trans_lt h2)

/-- Completeness of `Dynamics.Semigroup.SecondOrderPathSpace` when `V` and `H` are complete. -/
instance instCompleteSpaceSecondOrderPathSpace [CompleteSpace V] [CompleteSpace H]
    (J : V →L[ℝ] H) {T : ℝ} (hT : 0 ≤ T) : CompleteSpace (SecondOrderPathSpace J hT) :=
  (isClosed_secondOrderPathSpace J hT).completeSpace_coe

/-- Supremum seminorm on `Dynamics.Semigroup.SecondOrderPathSpace` measuring
`sup_{t ∈ [0, T]} ‖J (u t)‖`. -/
noncomputable def pathSupSeminorm (J : V →L[ℝ] H) {T : ℝ} (hT : 0 ≤ T)
    (w : SecondOrderPathSpace J hT) : ℝ :=
  ⨆ t : Icc (0 : ℝ) T, ‖J (w.1 t).fst‖

/-- Definitional formula for `Dynamics.Semigroup.pathSupSeminorm`. -/
lemma pathSupSeminorm_def (J : V →L[ℝ] H) {T : ℝ} (hT : 0 ≤ T) (w : SecondOrderPathSpace J hT) :
    pathSupSeminorm J hT w = ⨆ t : Icc (0 : ℝ) T, ‖J (w.1 t).fst‖ := rfl

private def pathJCMap (J : V →L[ℝ] H) {T : ℝ} (hT : 0 ≤ T) (w : SecondOrderPathSpace J hT) :
    C(Icc (0 : ℝ) T, H) :=
  ⟨fun t ↦ J (w.1 t).fst,
    J.continuous.comp ((WithLp.continuous_fst (p := 2) (α := V) (β := H)).comp w.1.continuous)⟩

private lemma pathSupSeminorm_eq_norm_pathJCMap (J : V →L[ℝ] H) {T : ℝ} (hT : 0 ≤ T)
    (w : SecondOrderPathSpace J hT) : pathSupSeminorm J hT w = ‖pathJCMap J hT w‖ :=
  (ContinuousMap.norm_eq_iSup_norm (pathJCMap J hT w)).symm

/-- When `J : V →L[ℝ] H` is a compact operator, `Dynamics.Semigroup.pathSupSeminorm J hT` is a
compact seminorm on `Dynamics.Semigroup.SecondOrderPathSpace J hT` (via Arzelà–Ascoli). -/
theorem isCompactSeminorm_pathSupSeminorm {J : V →L[ℝ] H} (hJ : IsCompactOperator J)
    {T : ℝ} (hT : 0 ≤ T) : IsCompactSeminorm (pathSupSeminorm J hT) := by
  have hadd : ∀ w₁ w₂ : SecondOrderPathSpace J hT,
      pathJCMap J hT (w₁ + w₂) = pathJCMap J hT w₁ + pathJCMap J hT w₂ := fun _ _ ↦ by
    ext t; simp [pathJCMap]
  have hsub : ∀ w₁ w₂ : SecondOrderPathSpace J hT,
      pathJCMap J hT (w₁ - w₂) = pathJCMap J hT w₁ - pathJCMap J hT w₂ := fun _ _ ↦ by
    ext t; simp [pathJCMap]
  have hsmul : ∀ (c : ℝ) (w : SecondOrderPathSpace J hT),
      pathJCMap J hT (c • w) = c • pathJCMap J hT w := fun _ _ ↦ by ext t; simp [pathJCMap]
  refine ⟨by
      rw [pathSupSeminorm_eq_norm_pathJCMap]; exact norm_eq_zero.mpr (by ext; simp [pathJCMap]),
    fun w ↦ by rw [pathSupSeminorm_eq_norm_pathJCMap]; exact norm_nonneg _,
    fun c w ↦ by simp_rw [pathSupSeminorm_eq_norm_pathJCMap, hsmul, norm_smul, Real.norm_eq_abs],
    fun w₁ w₂ ↦ by simp_rw [pathSupSeminorm_eq_norm_pathJCMap, hadd]; exact norm_add_le _ _,
    fun u hu ↦ ?_⟩
  rcases hu.subset_closedBall 0 with ⟨R, hR⟩
  have huR : ∀ k : ℕ, ‖(u k).1‖ ≤ R := fun k ↦ mem_closedBall_zero_iff.mp (hR (mem_range_self k))
  rcases hJ.image_subset_compact_of_bounded (isBounded_closedBall (x := (0 : V)) (r := R)) with
    ⟨K_H, hK_H, hK_sub⟩
  let f : ℕ → BoundedContinuousFunction (Icc (0 : ℝ) T) H :=
    fun k ↦ BoundedContinuousFunction.mkOfCompact (pathJCMap J hT (u k))
  have hf_in : ∀ g (t : Icc (0 : ℝ) T), g ∈ range f → g t ∈ K_H := by
    rintro _ t ⟨k, rfl⟩
    exact hK_sub ⟨((u k).1 t).fst, mem_closedBall_zero_iff.mpr
      ((WithLp.norm_fst_le (α := V) _).trans (((u k).1.norm_coe_le_norm t).trans (huR k))), rfl⟩
  have hf_lip : ∀ k : ℕ, ∀ t₁ t₂ : Icc (0 : ℝ) T, dist (f k t₁) (f k t₂) ≤ R * dist t₁ t₂ := by
    intro k t₁ t₂; rw [dist_eq_norm]
    have hi : ∀ t : Icc (0 : ℝ) T,
        IntervalIntegrable (fun τ ↦ ((u k).1 (projIcc 0 T hT τ)).snd) volume 0 t := fun t ↦
      (continuous_snd_projIcc hT (u k).1).intervalIntegrable 0 t
    have hdiff : f k t₁ - f k t₂ =
        ∫ τ in (t₂ : ℝ)..(t₁ : ℝ), ((u k).1 (projIcc 0 T hT τ)).snd := by
      change J ((u k).1 t₁).fst - J ((u k).1 t₂).fst = _
      rw [(u k).2 t₁, (u k).2 t₂, add_sub_add_left_eq_sub,
        intervalIntegral.integral_interval_sub_left (hi t₁) (hi t₂)]
    rw [hdiff]
    exact (intervalIntegral.norm_integral_le_of_norm_le_const fun τ _ ↦
      (WithLp.norm_snd_le (α := V) _).trans
        (((u k).1.norm_coe_le_norm _).trans (huR k))).trans_eq
      (by rw [Subtype.dist_eq, Real.dist_eq, mul_comm])
  have hf_eq : Equicontinuous (fun (p : range f) (t : Icc (0 : ℝ) T) ↦ p.1 t) :=
    Metric.equicontinuous_of_continuity_modulus (fun d ↦ R * d)
      (by simpa using (continuous_id.const_mul R).tendsto 0) _
      fun t₁ t₂ p ↦ by rcases p.2 with ⟨k, hk⟩; rw [← hk]; exact hf_lip k t₁ t₂
  rcases (BoundedContinuousFunction.arzela_ascoli K_H hK_H (range f) hf_in hf_eq).isSeqCompact
    (fun k ↦ subset_closure (mem_range_self k)) with ⟨g, -, φ, hφ, hlim⟩
  refine ⟨φ, hφ, fun ε hε ↦ ?_⟩
  rcases Metric.cauchySeq_iff.mp hlim.cauchySeq ε hε with ⟨N, hN⟩
  exact ⟨N, fun m hm k hk ↦ by
    rw [pathSupSeminorm_eq_norm_pathJCMap, hsub, ← dist_eq_norm,
      ← BoundedContinuousFunction.dist_mkOfCompact]; exact hN m hm k hk⟩

/-- **Chueshov continuous-time second-order quasi-stability fractal-dimension theorem**:
if `K ⊆ WithLp 2 (V × H)` is compact and strictly invariant under a continuous semigroup `S` whose
trajectories on `K` satisfy `J (S t z).1 = J z.1 + ∫ τ in 0..t, (S τ z).2`, are locally
Lipschitz in initial data on `[0, T]`, and obey the stabilizability estimate
`‖S T x - S T y‖ ^ 2 ≤ θ * ‖x - y‖ ^ 2 + C * ⨆ τ ∈ [0, T], ‖J (S τ x).1 - J (S τ y).1‖ ^ 2`
with `θ ∈ [0, 1)` and compact `J : V →L[ℝ] H`, then `Metric.HasFiniteUpperBoxDim K`. -/
theorem hasFiniteUpperBoxDim_of_secondOrder_stabilizability {J : V →L[ℝ] H}
    (hJ : IsCompactOperator J) {S : ℝ → WithLp 2 (V × H) → WithLp 2 (V × H)}
    (hS : IsContinuousSemigroup S) {K : Set (WithLp 2 (V × H))} (hK : IsCompact K)
    (hK_inv : IsStrictlyInvariant S K) {T : ℝ} (hT : 0 < T)
    (h_time : ∀ z ∈ K, ContinuousOn (fun t ↦ S t z) (Icc 0 T))
    (h_int : ∀ z ∈ K, ∀ t ∈ Icc (0 : ℝ) T,
      J (S t z).fst = J z.fst + ∫ τ in (0 : ℝ)..t, (S τ z).snd)
    (h_lip : ∃ L_T : ℝ, 0 ≤ L_T ∧
      ∀ t ∈ Icc (0 : ℝ) T, ∀ x ∈ K, ∀ y ∈ K, ‖S t x - S t y‖ ≤ L_T * ‖x - y‖)
    (h_stab : ∃ θ ∈ Ico (0 : ℝ) 1, ∃ C ≥ 0, ∀ x ∈ K, ∀ y ∈ K,
      ‖S T x - S T y‖ ^ 2 ≤ θ * ‖x - y‖ ^ 2 +
        C * ⨆ τ : Icc (0 : ℝ) T, ‖J (S (τ : ℝ) x).fst - J (S (τ : ℝ) y).fst‖ ^ 2) :
    HasFiniteUpperBoxDim K := by
  classical
  rcases h_lip with ⟨L_T, hL_T, h_lip_bound⟩
  rcases h_stab with ⟨θ, hθ, C, hC, h_stab_bound⟩
  let Φ : WithLp 2 (V × H) → SecondOrderPathSpace J hT.le := fun z ↦
    if hz : z ∈ K then
      let f : C(Icc (0 : ℝ) T, WithLp 2 (V × H)) :=
        ⟨(Icc 0 T).domRestrict fun t ↦ S t z,
          continuousOn_iff_continuous_domRestrict.mp (h_time z hz)⟩
      ⟨f, fun t ↦ by
        have hint_eq : ∫ τ in (0 : ℝ)..(t : ℝ), (f (projIcc 0 T hT.le τ)).snd =
            ∫ τ in (0 : ℝ)..(t : ℝ), (S τ z).snd :=
          intervalIntegral.integral_congr_ae (ae_of_all _ fun τ hτ ↦ by
            rw [uIoc_of_le t.2.1] at hτ
            simp [f, projIcc_of_mem hT.le ⟨hτ.1.le, hτ.2.trans t.2.2⟩])
        rw [hint_eq]; simpa [f, hS.map_zero z] using h_int z hz t.1 t.2⟩
    else 0
  have hΦ_apply : ∀ {z : WithLp 2 (V × H)} (hz : z ∈ K) (t : Icc (0 : ℝ) T),
      (Φ z).1 t = S (t : ℝ) z := fun {z} hz t ↦ by dsimp only [Φ]; split_ifs; rfl
  have hΦ_lip : ∀ x ∈ K, ∀ y ∈ K, ‖Φ x - Φ y‖ ≤ L_T * dist x y := fun x hx y hy ↦ by
    change ‖(Φ x).1 - (Φ y).1‖ ≤ L_T * dist x y
    rw [ContinuousMap.norm_le _ (mul_nonneg hL_T dist_nonneg), dist_eq_norm]
    intro t; rw [ContinuousMap.sub_apply, hΦ_apply hx t, hΦ_apply hy t]
    exact h_lip_bound t.1 t.2 x hx y hy
  have h_sqz : ∀ x ∈ K, ∀ y ∈ K, dist (S T x) (S T y) ≤
      Real.sqrt θ * dist x y + Real.sqrt C * pathSupSeminorm J hT.le (Φ x - Φ y) :=
    fun x hx y hy ↦ by
      have : Nonempty (Icc (0 : ℝ) T) := ⟨⟨0, left_mem_Icc.mpr hT.le⟩⟩
      have hsup_le : (⨆ τ : Icc (0 : ℝ) T, ‖J (S (τ : ℝ) x).fst - J (S (τ : ℝ) y).fst‖ ^ 2) ≤
          pathSupSeminorm J hT.le (Φ x - Φ y) ^ 2 := ciSup_le fun τ ↦ by
        have hτ_eq : J (S (τ : ℝ) x).fst - J (S (τ : ℝ) y).fst = J ((Φ x - Φ y).1 τ).fst := by
          change _ = J (((Φ x).1 τ - (Φ y).1 τ).fst)
          rw [hΦ_apply hx τ, hΦ_apply hy τ, WithLp.sub_fst, map_sub]
        rw [hτ_eq, pathSupSeminorm_eq_norm_pathJCMap]
        exact pow_le_pow_left₀ (norm_nonneg _)
          ((pathJCMap J hT.le (Φ x - Φ y)).norm_coe_le_norm τ) 2
      have hnn1 : 0 ≤ Real.sqrt θ * ‖x - y‖ := mul_nonneg (Real.sqrt_nonneg θ) (norm_nonneg _)
      have hnn2 : 0 ≤ Real.sqrt C * pathSupSeminorm J hT.le (Φ x - Φ y) :=
        mul_nonneg (Real.sqrt_nonneg C) ((isCompactSeminorm_pathSupSeminorm hJ hT.le).nonneg _)
      have h_sq : ‖S T x - S T y‖ ^ 2 ≤
          (Real.sqrt θ * ‖x - y‖ + Real.sqrt C * pathSupSeminorm J hT.le (Φ x - Φ y)) ^ 2 := by
        calc ‖S T x - S T y‖ ^ 2 ≤ θ * ‖x - y‖ ^ 2 + C * ⨆ τ : Icc (0 : ℝ) T,
              ‖J (S (τ : ℝ) x).fst - J (S (τ : ℝ) y).fst‖ ^ 2 := h_stab_bound x hx y hy
          _ ≤ θ * ‖x - y‖ ^ 2 + C * pathSupSeminorm J hT.le (Φ x - Φ y) ^ 2 := by gcongr
          _ = (Real.sqrt θ * ‖x - y‖) ^ 2 +
                (Real.sqrt C * pathSupSeminorm J hT.le (Φ x - Φ y)) ^ 2 := by
                rw [mul_pow, mul_pow, Real.sq_sqrt hθ.1, Real.sq_sqrt hC]
          _ ≤ (Real.sqrt θ * ‖x - y‖ + Real.sqrt C * pathSupSeminorm J hT.le (Φ x - Φ y)) ^ 2 := by
                nlinarith [mul_nonneg hnn1 hnn2]
      rw [dist_eq_norm, dist_eq_norm]
      exact (le_abs_self _).trans
        ((sq_le_sq.mp h_sq).trans_eq (abs_of_nonneg (add_nonneg hnn1 hnn2)))
  exact hasFiniteUpperBoxDim_of_lipschitz_compactSeminorm_squeezing hK (hK_inv hT.le).symm.subset
    (isCompactSeminorm_pathSupSeminorm hJ hT.le)
    ⟨Real.sqrt_nonneg θ, (Real.sqrt_lt' zero_lt_one).mpr (by simpa using hθ.2)⟩
    (Real.sqrt_nonneg C) hΦ_lip h_sqz

/-- Integral-form corollary of
`Dynamics.Semigroup.hasFiniteUpperBoxDim_of_secondOrder_stabilizability`. -/
theorem hasFiniteUpperBoxDim_of_secondOrder_stabilizability_integral {J : V →L[ℝ] H}
    (hJ : IsCompactOperator J) {S : ℝ → WithLp 2 (V × H) → WithLp 2 (V × H)}
    (hS : IsContinuousSemigroup S) {K : Set (WithLp 2 (V × H))} (hK : IsCompact K)
    (hK_inv : IsStrictlyInvariant S K) {T : ℝ} (hT : 0 < T)
    (h_time : ∀ z ∈ K, ContinuousOn (fun t ↦ S t z) (Icc 0 T))
    (h_int : ∀ z ∈ K, ∀ t ∈ Icc (0 : ℝ) T,
      J (S t z).fst = J z.fst + ∫ τ in (0 : ℝ)..t, (S τ z).snd)
    (h_lip : ∃ L_T : ℝ, 0 ≤ L_T ∧
      ∀ t ∈ Icc (0 : ℝ) T, ∀ x ∈ K, ∀ y ∈ K, ‖S t x - S t y‖ ≤ L_T * ‖x - y‖)
    (h_stab : ∃ θ ∈ Ico (0 : ℝ) 1, ∃ C ≥ 0, ∀ x ∈ K, ∀ y ∈ K,
      ‖S T x - S T y‖ ^ 2 ≤ θ * ‖x - y‖ ^ 2 +
        C * ∫ τ in (0 : ℝ)..T, ‖J (S τ x).fst - J (S τ y).fst‖ ^ 2) :
    HasFiniteUpperBoxDim K := by
  rcases h_stab with ⟨θ, hθ, C, hC, h_stab_bound⟩
  refine hasFiniteUpperBoxDim_of_secondOrder_stabilizability hJ hS hK hK_inv hT h_time h_int
    h_lip ⟨θ, hθ, C * T, mul_nonneg hC hT.le, fun x hx y hy ↦ ?_⟩
  let g : ℝ → ℝ := fun τ ↦ ‖J (S τ x).fst - J (S τ y).fst‖ ^ 2
  have hJF : Continuous (fun z : WithLp 2 (V × H) ↦ J z.fst) :=
    J.continuous.comp (WithLp.continuous_fst (p := 2) (α := V) (β := H))
  have hg_cont : ContinuousOn g (Icc 0 T) :=
    (((hJF.comp_continuousOn (h_time x hx)).sub (hJF.comp_continuousOn (h_time y hy))).norm).pow 2
  have h_bdd : BddAbove (range fun τ : Icc (0 : ℝ) T ↦ g τ.1) := by
    rcases isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.mpr hT.le⟩ hg_cont with ⟨t₀, _, ht₀⟩
    exact ⟨g t₀, by rintro _ ⟨τ, rfl⟩; exact ht₀ τ.2⟩
  have hmono := intervalIntegral.integral_mono_on hT.le (hg_cont.intervalIntegrable_of_Icc hT.le)
    (intervalIntegrable_const (μ := volume)) fun τ hτ ↦ le_ciSup h_bdd ⟨τ, hτ⟩
  have h_int_le : ∫ τ in (0 : ℝ)..T, g τ ≤ T * ⨆ τ : Icc (0 : ℝ) T, g τ.1 := by
    simpa [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm] using hmono
  calc ‖S T x - S T y‖ ^ 2 ≤ θ * ‖x - y‖ ^ 2 + C * ∫ τ in (0 : ℝ)..T, g τ := h_stab_bound x hx y hy
    _ ≤ θ * ‖x - y‖ ^ 2 + C * (T * ⨆ τ : Icc (0 : ℝ) T, g τ.1) := by gcongr
    _ = θ * ‖x - y‖ ^ 2 + (C * T) * ⨆ τ : Icc (0 : ℝ) T, g τ.1 := by ring

end SecondOrderStabilizability

/-! ### Time-Lipschitz regularity of complete trajectories -/

section CompleteTrajectoryRegularity
open Set Filter Topology Bornology Metric MeasureTheory
variable {E : Type*} [SeminormedAddCommGroup E]

private lemma lipschitz_completeTrajectory_of_stabilizability_along {S : ℝ → E → E} {K : Set E}
    (hK : IsBounded K) {γ : ℝ → E} (hγ : IsCompleteTrajectory S γ) (hγK : ∀ t : ℝ, γ t ∈ K)
    {b : ℝ → ℝ} (hb : Tendsto b atTop (𝓝 0)) {C_s : ℝ} (hCs : 0 ≤ C_s) {n : E → ℝ}
    (h_stab_γ : ∀ t ≥ 0, ∀ u h : ℝ, 0 ≤ h →
      ‖S t (γ (u + h)) - S t (γ u)‖ ^ 2 ≤ b t * ‖γ (u + h) - γ u‖ ^ 2 +
        C_s * ⨆ s : Icc (0 : ℝ) t, n (S (s : ℝ) (γ (u + h)) - S (s : ℝ) (γ u)) ^ 2)
    (h_abs : ∃ ε ≥ 0, ∃ C_e ≥ 0, ∃ L_m ≥ 0, C_s * ε < 1 ∧ ∀ t h : ℝ, 0 ≤ h →
      n (γ (t + h) - γ t) ^ 2 ≤ ε * ‖γ (t + h) - γ t‖ ^ 2 + C_e * (L_m * h) ^ 2) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ t₁ t₂ : ℝ, ‖γ t₁ - γ t₂‖ ≤ L * |t₁ - t₂| := by
  rcases h_abs with ⟨ε, hε, C_e, hCe, L_m, hLm, hCsε, h_abs_bound⟩
  rcases hK.subset_closedBall 0 with ⟨R, hR⟩
  have hγ_norm : ∀ t : ℝ, ‖γ t‖ ≤ R := fun t ↦ mem_closedBall_zero_iff.mp (hR (hγK t))
  let M : ℝ → ℝ := fun h ↦ sSup (range fun τ : ℝ ↦ ‖γ (τ + h) - γ τ‖)
  have hM_bdd : ∀ h : ℝ, BddAbove (range fun τ : ℝ ↦ ‖γ (τ + h) - γ τ‖) := fun h ↦ ⟨2 * R, by
    rintro _ ⟨τ, rfl⟩; linarith [norm_sub_le (γ (τ + h)) (γ τ), hγ_norm (τ + h), hγ_norm τ]⟩
  have hle_M : ∀ τ h : ℝ, ‖γ (τ + h) - γ τ‖ ≤ M h := fun τ h ↦ le_csSup (hM_bdd h) ⟨τ, rfl⟩
  have hM_nn : ∀ h : ℝ, 0 ≤ M h := fun h ↦ (norm_nonneg (γ (0 + h) - γ 0)).trans (hle_M 0 h)
  let q : ℝ := (1 - C_s * ε) / 2
  have hq : 0 < q := by dsimp [q]; linarith
  rcases (Metric.tendsto_atTop.mp hb) q hq with ⟨T₀, hT₀⟩
  let t₀ : ℝ := max T₀ 1
  have ht₀_pos : 0 < t₀ := lt_of_lt_of_le zero_lt_one (le_max_right T₀ 1)
  have hbt₀ : b t₀ ≤ q := by
    have hlt := hT₀ t₀ (le_max_left T₀ 1)
    rw [Real.dist_eq, sub_zero] at hlt; exact (le_abs_self _).trans hlt.le
  refine ⟨Real.sqrt (C_s * C_e / q) * L_m, by positivity, ?_⟩
  have h_pos_step : ∀ h : ℝ, 0 ≤ h → M h ≤ (Real.sqrt (C_s * C_e / q) * L_m) * h := fun h hh ↦ by
    have : Nonempty (Icc (0 : ℝ) t₀) := ⟨⟨0, left_mem_Icc.mpr ht₀_pos.le⟩⟩
    have hpoint : ∀ τ : ℝ, ‖γ (τ + h) - γ τ‖ ^ 2 ≤
        (q + C_s * ε) * M h ^ 2 + C_s * C_e * (L_m * h) ^ 2 := fun τ ↦ by
      have hSx : ∀ s : ℝ, 0 ≤ s → S s (γ (τ - t₀ + h)) = γ ((τ - t₀ + s) + h) := fun s hs ↦ by
        simpa [add_right_comm] using (hγ (τ - t₀ + h) hs).symm
      have hSy : ∀ s : ℝ, 0 ≤ s → S s (γ (τ - t₀)) = γ (τ - t₀ + s) :=
        fun s hs ↦ (hγ (τ - t₀) hs).symm
      have h_sup : (⨆ s : Icc (0 : ℝ) t₀,
          n (S (s : ℝ) (γ (τ - t₀ + h)) - S (s : ℝ) (γ (τ - t₀))) ^ 2) ≤
          ε * M h ^ 2 + C_e * (L_m * h) ^ 2 := ciSup_le fun s ↦ by
        rw [hSx s.1 s.2.1, hSy s.1 s.2.1]
        exact (h_abs_bound (τ - t₀ + s.1) h hh).trans (add_le_add_left
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hle_M _ h) 2) hε) _)
      have hb_term : b t₀ * ‖γ (τ - t₀ + h) - γ (τ - t₀)‖ ^ 2 ≤ q * M h ^ 2 :=
        (mul_le_mul_of_nonneg_right hbt₀ (sq_nonneg _)).trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hle_M (τ - t₀) h) 2) hq.le)
      have hmain := h_stab_γ t₀ ht₀_pos.le (τ - t₀) h hh
      have hSt₀x : S t₀ (γ (τ - t₀ + h)) = γ (τ + h) := by
        simpa [sub_add_cancel] using hSx t₀ ht₀_pos.le
      have hSt₀y : S t₀ (γ (τ - t₀)) = γ τ := by simpa [sub_add_cancel] using hSy t₀ ht₀_pos.le
      rw [hSt₀x, hSt₀y] at hmain; linarith [mul_le_mul_of_nonneg_left h_sup hCs]
    let B : ℝ := (q + C_s * ε) * M h ^ 2 + C_s * C_e * (L_m * h) ^ 2
    have hB_nn : 0 ≤ B := add_nonneg (mul_nonneg (by positivity) (sq_nonneg _)) (by positivity)
    have hM_sq : M h ^ 2 ≤ B :=
      (pow_le_pow_left₀ (hM_nn h) (csSup_le ⟨‖γ (0 + h) - γ 0‖, 0, rfl⟩ <| by
        rintro _ ⟨τ, rfl⟩; exact Real.le_sqrt_of_sq_le (hpoint τ)) 2).trans_eq (Real.sq_sqrt hB_nn)
    have hq_mul : q * M h ^ 2 ≤ C_s * C_e * (L_m * h) ^ 2 := by
      have : 1 - (q + C_s * ε) = q := by dsimp [q]; ring
      nlinarith
    have hdiv : M h ^ 2 ≤ ((Real.sqrt (C_s * C_e / q) * L_m) * h) ^ 2 := by
      calc M h ^ 2 ≤ (C_s * C_e / q) * (L_m * h) ^ 2 := by
            rw [div_mul_eq_mul_div, le_div_iff₀' hq]; exact hq_mul
        _ = Real.sqrt (C_s * C_e / q) ^ 2 * (L_m * h) ^ 2 := by rw [Real.sq_sqrt (by positivity)]
        _ = ((Real.sqrt (C_s * C_e / q) * L_m) * h) ^ 2 := by ring
    exact (le_abs_self _).trans ((sq_le_sq.mp hdiv).trans_eq (abs_of_nonneg (by positivity)))
  intro t₁ t₂
  rcases le_total t₂ t₁ with hle | hle
  · have hh : 0 ≤ t₁ - t₂ := sub_nonneg.mpr hle
    rw [show γ t₁ - γ t₂ = γ (t₂ + (t₁ - t₂)) - γ t₂ by rw [add_sub_cancel], abs_of_nonneg hh]
    exact (hle_M t₂ (t₁ - t₂)).trans (h_pos_step (t₁ - t₂) hh)
  · have hh : 0 ≤ t₂ - t₁ := sub_nonneg.mpr hle
    rw [norm_sub_rev, abs_sub_comm,
      show γ t₂ - γ t₁ = γ (t₁ + (t₂ - t₁)) - γ t₁ by rw [add_sub_cancel], abs_of_nonneg hh]
    exact (hle_M t₁ (t₂ - t₁)).trans (h_pos_step (t₂ - t₁) hh)

/-- **Time-Lipschitz regularity of bounded complete trajectories**: if `γ : ℝ → E` is a complete
trajectory of `S` in a bounded set `K ⊆ E`, `b t → 0` as `t → ∞`,
`‖S t x - S t y‖ ^ 2 ≤ b t * ‖x - y‖ ^ 2 + C_s * ⨆ s ∈ [0, t], n (S s x - S s y) ^ 2` on `K`,
and `n (γ (t + h) - γ t) ^ 2 ≤ ε * ‖γ (t + h) - γ t‖ ^ 2 + C_e * (L_m * h) ^ 2` with
`C_s * ε < 1`, then `γ` is globally Lipschitz on `ℝ`. -/
theorem lipschitz_completeTrajectory_of_stabilizability {S : ℝ → E → E} {K : Set E}
    (hK : IsBounded K) {γ : ℝ → E} (hγ : IsCompleteTrajectory S γ) (hγK : ∀ t : ℝ, γ t ∈ K)
    {b : ℝ → ℝ} (hb : Tendsto b atTop (𝓝 0)) {C_s : ℝ} (hCs : 0 ≤ C_s) {n : E → ℝ}
    (h_stab : ∀ t ≥ 0, ∀ x ∈ K, ∀ y ∈ K,
      ‖S t x - S t y‖ ^ 2 ≤
        b t * ‖x - y‖ ^ 2 + C_s * ⨆ s : Icc (0 : ℝ) t, n (S (s : ℝ) x - S (s : ℝ) y) ^ 2)
    (h_abs : ∃ ε ≥ 0, ∃ C_e ≥ 0, ∃ L_m ≥ 0, C_s * ε < 1 ∧ ∀ t h : ℝ, 0 ≤ h →
      n (γ (t + h) - γ t) ^ 2 ≤ ε * ‖γ (t + h) - γ t‖ ^ 2 + C_e * (L_m * h) ^ 2) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ t₁ t₂ : ℝ, ‖γ t₁ - γ t₂‖ ≤ L * |t₁ - t₂| :=
  lipschitz_completeTrajectory_of_stabilizability_along hK hγ hγK hb hCs
    (fun t ht u h _ ↦ h_stab t ht (γ (u + h)) (hγK _) (γ u) (hγK _)) h_abs

/-- **Exponential-integral stabilizability corollary for complete trajectories**: if
`‖S t x - S t y‖ ^ 2 ≤ C₀ * exp (-α * t) * ‖x - y‖ ^ 2 + C₁ * ∫ s in 0..t, exp (-α * (t - s)) *
n (S s x - S s y) ^ 2` with `α > 0` and `(C₁ / α) * ε < 1`, then any complete trajectory in a
bounded set `K` satisfying the `n`-absorption estimate is globally Lipschitz on `ℝ`. -/
theorem lipschitz_completeTrajectory_of_exp_integral_stabilizability {S : ℝ → E → E} {K : Set E}
    (hK : IsBounded K) {γ : ℝ → E} (hγ : IsCompleteTrajectory S γ) (hγK : ∀ t : ℝ, γ t ∈ K)
    {α C₀ C₁ : ℝ} (hα : 0 < α) (hC₁ : 0 ≤ C₁) {n : E → ℝ}
    (h_int : ∀ t ≥ 0, ∀ x ∈ K, ∀ y ∈ K,
      IntervalIntegrable (fun s ↦ Real.exp (-α * (t - s)) * n (S s x - S s y) ^ 2) volume 0 t)
    (h_stab : ∀ t ≥ 0, ∀ x ∈ K, ∀ y ∈ K,
      ‖S t x - S t y‖ ^ 2 ≤ C₀ * Real.exp (-α * t) * ‖x - y‖ ^ 2 +
        C₁ * ∫ s in (0 : ℝ)..t, Real.exp (-α * (t - s)) * n (S s x - S s y) ^ 2)
    (h_abs : ∃ ε ≥ 0, ∃ C_e ≥ 0, ∃ L_m ≥ 0, (C₁ / α) * ε < 1 ∧ ∀ t h : ℝ, 0 ≤ h →
      n (γ (t + h) - γ t) ^ 2 ≤ ε * ‖γ (t + h) - γ t‖ ^ 2 + C_e * (L_m * h) ^ 2) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ t₁ t₂ : ℝ, ‖γ t₁ - γ t₂‖ ≤ L * |t₁ - t₂| := by
  rcases h_abs with ⟨ε, hε, C_e, hCe, L_m, hLm, hC₁ε, h_abs_bound⟩
  rcases hK.subset_closedBall 0 with ⟨R, hR⟩
  have hγ_norm : ∀ t : ℝ, ‖γ t‖ ≤ R := fun t ↦ mem_closedBall_zero_iff.mp (hR (hγK t))
  have hb : Tendsto (fun t : ℝ ↦ C₀ * Real.exp (-α * t)) atTop (𝓝 0) := by
    simpa using (((Real.tendsto_exp_atBot).comp
      (Filter.tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hα))).const_mul C₀)
  refine lipschitz_completeTrajectory_of_stabilizability_along hK hγ hγK hb (div_nonneg hC₁ hα.le)
    (fun t ht u h hh ↦ ?_) ⟨ε, hε, C_e, hCe, L_m, hLm, hC₁ε, h_abs_bound⟩
  let x := γ (u + h); let y := γ u
  have h_bdd : BddAbove (range fun s : Icc (0 : ℝ) t ↦ n (S (s : ℝ) x - S (s : ℝ) y) ^ 2) := by
    refine ⟨ε * (2 * R) ^ 2 + C_e * (L_m * h) ^ 2, ?_⟩; rintro _ ⟨s, rfl⟩; dsimp only
    have hSx : S s.1 x = γ ((u + s.1) + h) := by
      simpa [x, add_right_comm] using (hγ (u + h) s.2.1).symm
    have hSy : S s.1 y = γ (u + s.1) := (hγ u s.2.1).symm
    have hdiff : ‖γ ((u + s.1) + h) - γ (u + s.1)‖ ≤ 2 * R := by
      linarith [norm_sub_le (γ ((u + s.1) + h)) (γ (u + s.1)),
        hγ_norm ((u + s.1) + h), hγ_norm (u + s.1)]
    rw [hSx, hSy]
    exact (h_abs_bound (u + s.1) h hh).trans (add_le_add_left
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hdiff 2) hε) _)
  let M := ⨆ s : Icc (0 : ℝ) t, n (S (s : ℝ) x - S (s : ℝ) y) ^ 2
  have hM_nn : 0 ≤ M := (sq_nonneg _).trans (le_ciSup h_bdd ⟨0, left_mem_Icc.mpr ht⟩)
  have hexp_cont : Continuous (fun s : ℝ ↦ Real.exp (-α * (t - s))) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))
  have h_exp_int : ∫ s in (0 : ℝ)..t, Real.exp (-α * (t - s)) = (1 - Real.exp (-α * t)) / α := by
    have hderiv : ∀ s ∈ uIcc (0 : ℝ) t,
        HasDerivAt (fun v ↦ Real.exp (-α * (t - v)) / α) (Real.exp (-α * (t - s))) s := fun s _ ↦ by
      have hd : HasDerivAt (fun v ↦ -α * (t - v)) α s := by
        simpa using ((hasDerivAt_const s t).sub (hasDerivAt_id s)).const_mul (-α)
      simpa [mul_div_cancel_right₀ _ hα.ne'] using (hd.exp).div_const α
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hexp_cont.intervalIntegrable 0 t)]
    simp [sub_div]
  have hmono := intervalIntegral.integral_mono_on ht (h_int t ht x (hγK _) y (hγK _))
    (f := fun s ↦ Real.exp (-α * (t - s)) * n (S s x - S s y) ^ 2)
    (g := fun s ↦ Real.exp (-α * (t - s)) * M)
    ((hexp_cont.mul continuous_const).intervalIntegrable 0 t)
    fun s hs ↦ mul_le_mul_of_nonneg_left (le_ciSup h_bdd ⟨s, hs⟩) (Real.exp_pos _).le
  have hint_le : ∫ s in (0 : ℝ)..t, Real.exp (-α * (t - s)) * n (S s x - S s y) ^ 2 ≤ M / α := by
    rw [intervalIntegral.integral_mul_const, h_exp_int] at hmono
    exact hmono.trans ((mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (by linarith [Real.exp_pos (-α * t)]) hα.le) hM_nn).trans_eq
      (one_div_mul_eq_div α M))
  calc ‖S t x - S t y‖ ^ 2 ≤ C₀ * Real.exp (-α * t) * ‖x - y‖ ^ 2 +
          C₁ * ∫ s in (0 : ℝ)..t, Real.exp (-α * (t - s)) * n (S s x - S s y) ^ 2 :=
        h_stab t ht x (hγK _) y (hγK _)
    _ ≤ C₀ * Real.exp (-α * t) * ‖x - y‖ ^ 2 + C₁ * (M / α) := by gcongr
    _ = C₀ * Real.exp (-α * t) * ‖x - y‖ ^ 2 + (C₁ / α) * M := by ring

end CompleteTrajectoryRegularity

/-! ### Non-vacuity witnesses and sharpness counterexamples -/

section ExamplesAndCounterexamples
open Set Metric Bornology
open scoped ENNReal

/-- The absolute value `x ↦ |x|` is a nontrivial compact seminorm on `ℝ`. -/
theorem isCompactSeminorm_abs_real : IsCompactSeminorm (fun x : ℝ ↦ |x|) := by
  refine ⟨abs_zero, abs_nonneg, fun c x ↦ abs_mul c x, abs_add_le, fun u hu ↦ ?_⟩
  rcases hu.isCompact_closure.isSeqCompact (fun k ↦ subset_closure (mem_range_self k)) with
    ⟨x₀, -, φ, hφ, hlim⟩
  refine ⟨φ, hφ, fun ε hε ↦ ?_⟩
  rcases Metric.cauchySeq_iff.mp hlim.cauchySeq ε hε with ⟨N, hN⟩
  exact ⟨N, fun m hm k hk ↦ by simpa [Function.comp_apply, Real.dist_eq] using hN m hm k hk⟩

/-- Coordinate evaluation `x ↦ |x 0|` is a nontrivial compact seminorm on `ℓ^∞(ℕ, ℝ)`. -/
theorem isCompactSeminorm_eval_zero_lInfty :
    IsCompactSeminorm (fun x : lp (fun _ : ℕ ↦ ℝ) ∞ ↦ |x 0|) := by
  refine ⟨by simp, fun x ↦ abs_nonneg _, fun c x ↦ abs_mul c (x 0), fun x y ↦ abs_add_le _ _,
    fun u hu ↦ ?_⟩
  rcases hu.subset_closedBall 0 with ⟨R, hR⟩
  exact isCompactSeminorm_abs_real.exists_subseq_cauchy (isBounded_iff_forall_norm_le.mpr ⟨R, by
    rintro _ ⟨k, rfl⟩
    exact (lp.norm_apply_le_norm ENNReal.top_ne_zero (u k) 0).trans
      (mem_closedBall_zero_iff.mp (hR (mem_range_self k)))⟩)

/-- The ambient norm on `ℓ^∞(ℕ, ℝ)` is **not** a compact seminorm. -/
theorem not_isCompactSeminorm_norm_lInfty :
    ¬ IsCompactSeminorm (fun x : lp (fun _ : ℕ ↦ ℝ) ∞ ↦ ‖x‖) := fun hn ↦ by
  let e : ℕ → lp (fun _ : ℕ ↦ ℝ) ∞ := fun k ↦ lp.single (E := fun _ : ℕ ↦ ℝ) ∞ k 1
  have he_bdd : IsBounded (range e) := isBounded_iff_forall_norm_le.mpr ⟨1, by
    rintro _ ⟨k, rfl⟩; simp [e, lp.norm_single ENNReal.zero_lt_top]⟩
  rcases hn.exists_subseq_cauchy he_bdd with ⟨φ, hφ, hcauchy⟩
  rcases hcauchy (1 / 2) (by norm_num) with ⟨N, hN⟩
  have hlt := hN (N + 1) (Nat.le_succ N) N le_rfl
  have hne : φ (N + 1) ≠ φ N := (hφ (lt_add_one N)).ne'
  have hge : (1 : ℝ) ≤ ‖e (φ (N + 1)) - e (φ N)‖ := by
    simpa [e, lp.single_apply, hne] using
      lp.norm_apply_le_norm ENNReal.top_ne_zero (e (φ (N + 1)) - e (φ N)) (φ (N + 1))
  linarith

/-- Positive-dimensional witness on `[0, 1] ⊆ ℝ` for one-sided compact-seminorm squeezing. -/
theorem hasFiniteUpperBoxDim_Icc_zero_one_compactSeminorm :
    HasFiniteUpperBoxDim (Icc (0 : ℝ) 1) ∧
      (1 : ℝ) ≤ compactSeminormDimBound (fun x : ℝ ↦ |x|) (1 / 2) (1 / 2) 1 := by
  have hθ : (1 / 2 : ℝ) ∈ Ico (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hsqz : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
      ‖(id : ℝ → ℝ) x - id y‖ ≤ (1 / 2 : ℝ) * ‖x - y‖ + (1 / 2 : ℝ) * |x - y| :=
    fun x _ y _ ↦ by simp [Real.norm_eq_abs]; linarith [abs_nonneg (x - y)]
  refine ⟨hasFiniteUpperBoxDim_of_compactSeminorm_squeezing isCompact_Icc (by simp)
    isCompactSeminorm_abs_real hθ (by norm_num) hsqz, ?_⟩
  have hle := realUpperBoxDim_le_of_compactSeminorm_squeezing isCompact_Icc (by simp)
    isCompactSeminorm_abs_real hθ (by norm_num) hsqz
  rwa [realUpperBoxDim_Icc zero_lt_one] at hle

/-- **Sharpness of `θ < 1` in compact-seminorm squeezing**: on the closed unit ball `B` of
`ℓ^∞(ℕ, ℝ)`, `S_star = id` satisfies the boundary inequality with `θ = 1`, `c = 0`, and the
compact seminorm `x ↦ |x 0|`, yet `¬ HasFiniteUpperBoxDim B`. -/
theorem not_hasFiniteUpperBoxDim_closedBall_lInfty_theta_one :
    IsCompactSeminorm (fun x : lp (fun _ : ℕ ↦ ℝ) ∞ ↦ |x 0|) ∧
      closedBall (0 : lp (fun _ : ℕ ↦ ℝ) ∞) 1 ⊆
        id '' closedBall (0 : lp (fun _ : ℕ ↦ ℝ) ∞) 1 ∧
      (∀ x y : lp (fun _ : ℕ ↦ ℝ) ∞, ‖id x - id y‖ ≤ 1 * ‖x - y‖ + 0 * |(x - y) 0|) ∧
      ¬ HasFiniteUpperBoxDim (closedBall (0 : lp (fun _ : ℕ ↦ ℝ) ∞) 1) :=
  ⟨isCompactSeminorm_eval_zero_lInfty, by simp, fun x y ↦ by simp,
    not_hasFiniteUpperBoxDim_closedBall_lp_top⟩
end ExamplesAndCounterexamples
end Dynamics.Semigroup
