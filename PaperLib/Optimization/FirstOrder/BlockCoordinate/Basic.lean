module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Convex.Strong
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Semicontinuity.Defs

import PaperLib.Optimization.Minimax.ParametricEnvelope

/-!
# Exact Block-Coordinate Minimization: Constrained Strong Convexity and Hilbert Block Slices

Foundational variational and geometric infrastructure for exact block-coordinate minimization
(nonlinear Gauss–Seidel / alternating minimization) on `PiLp 2 E`.

Complementing constrained quadratic growth
(`PaperLib.Optimization.half_mul_norm_sub_sq_le_of_isMinOn`) and Hilbert-space constrained
minimizer attainment (`PaperLib.Optimization.existsUnique_isMinOn_of_strongConvexOn_closed`)
from `PaperLib.Optimization.Minimax.ParametricEnvelope`, this module establishes strict and
strong-convexity minimizer uniqueness, finite-dimensional norm-compactness of constrained sublevel
sets without interior-point assumptions, `DecidableEq`-free block coordinate insertion and isometric
coordinate embeddings on `PiLp 2 E`, feasible block slices, Nash block-coordinate optimality, exact
block-coordinate trajectories, canonical Hilbert single-step and sequence operators, and a concrete
two-dimensional box-constrained benchmark witness.

## Main definitions

- `PaperLib.Optimization.blockInsert`: `DecidableEq`-free block coordinate insertion on `PiLp 2 E`.
- `PaperLib.Optimization.blockSlice`: feasible coordinate slice `{u : E i | blockInsert x i u ∈ S}`.
- `PaperLib.Optimization.IsBlockCoordMinOn`: block-coordinate (Nash) optimality predicate.
- `PaperLib.Optimization.IsExactBlockSeq`: exact block-coordinate trajectory predicate.
- `PaperLib.Optimization.exactBlockStep`: canonical single-step exact block-coordinate update.
- `PaperLib.Optimization.exactBlockSeq`: canonical recursive exact block-coordinate trajectory.
- `PaperLib.Optimization.blockEmbedCLM`: continuous linear isometric coordinate embedding
  `E i →L[ℝ] PiLp 2 E`.
- `PaperLib.Optimization.benchmarkBox2D`, `PaperLib.Optimization.benchmarkQuad2D`: concrete
  two-dimensional box-constrained quadratic benchmark.

## Main results

- `PaperLib.Optimization.eq_of_isMinOn_of_strictConvexOn`,
  `PaperLib.Optimization.eq_of_isMinOn_of_strongConvexOn`,
  `PaperLib.Optimization.isCompact_sublevel_of_strongConvexOn_closed`: uniqueness of constrained
  minimizers under strict/strong convexity and finite-dimensional compactness of constrained
  sublevel sets.
- `PaperLib.Optimization.blockInsert_eq_add_blockEmbedCLM`,
  `PaperLib.Optimization.sum_blockEmbedCLM_sub`, `PaperLib.Optimization.continuous_blockInsert`,
  `PaperLib.Optimization.continuous_blockInsert_left`,
  `PaperLib.Optimization.hasFDerivAt_blockInsert`: multi-block telescoping decomposition,
  continuity, and Fréchet differentiability of block insertion.
- `PaperLib.Optimization.self_mem_blockSlice`, `PaperLib.Optimization.isClosed_blockSlice`,
  `PaperLib.Optimization.convex_blockSlice_of_convex`, `PaperLib.Optimization.blockSlice_pi_eq`:
  permanence of closedness, convexity, and Cartesian product structure under block slicing.
- `PaperLib.Optimization.isBlockCoordMinOn_of_isMinOn`,
  `PaperLib.Optimization.mem_of_isExactBlockSeq`,
  `PaperLib.Optimization.cost_succ_le_of_isExactBlockSeq`,
  `PaperLib.Optimization.antitone_of_isExactBlockSeq`,
  `PaperLib.Optimization.isExactBlockSeq_const_of_isBlockCoordMinOn`: feasibility invariance,
  monotone objective decrease, and Nash stationarity.
- `PaperLib.Optimization.exactBlockStep_spec`, `PaperLib.Optimization.exactBlockStep_eq_iff`,
  `PaperLib.Optimization.exactBlockStep_eq_blockInsert_iff`,
  `PaperLib.Optimization.exactBlockStep_eq_self_of_isBlockCoordMinOn`,
  `PaperLib.Optimization.isExactBlockSeq_exactBlockSeq`,
  `PaperLib.Optimization.eq_exactBlockSeq_of_isExactBlockSeq`,
  `PaperLib.Optimization.exactBlockSeq_eq_const_of_isBlockCoordMinOn`,
  `PaperLib.Optimization.existsUnique_isExactBlockSeq`: existence, uniqueness, and specification of
  canonical exact block-coordinate steps and trajectories on complete Hilbert blocks.
- `PaperLib.Optimization.exactBlockStep_benchmarkQuad2D_zero`: two-dimensional box-constrained
  benchmark verifying exact single-step update and strict cost decrease.

## References

- P. Tseng, *Convergence of a Block Coordinate Descent Method for Nondifferentiable Minimization*,
  J. Optim. Theory Appl. 109 (2001), 475–494, https://doi.org/10.1023/a:1017501703105.
- A. Beck and L. Tetruashvili, *On the Convergence of Block Coordinate Descent Type Methods*,
  SIAM J. Optim. 23 (2013), 2037–2060, https://doi.org/10.1137/120887679.
- S. J. Wright, *Coordinate descent algorithms*, Math. Program. 151 (2015), 3–34,
  https://doi.org/10.1007/s10107-015-0892-3.
- A. Beck, *First-Order Methods in Optimization*, SIAM, 2017,
  https://doi.org/10.1137/1.9781611974997.
-/

public section

open Filter Set WithLp
open scoped Topology

namespace PaperLib.Optimization

/-! ### 1. Constrained Strict/Strong Convexity Uniqueness and Compact Sublevels -/

section ConstrainedStrongConvexity

/-- Any two minimizers of a strictly convex function `f` on `s` coincide. -/
theorem eq_of_isMinOn_of_strictConvexOn {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {s : Set H} {f : H → ℝ} {x₁ x₂ : H} (hf : StrictConvexOn ℝ s f)
    (hx₁ : x₁ ∈ s) (hmin₁ : IsMinOn f s x₁) (hx₂ : x₂ ∈ s) (hmin₂ : IsMinOn f s x₂) :
    x₁ = x₂ := by
  by_contra hne
  have hmid_mem : (1 / 2 : ℝ) • x₁ + (1 / 2 : ℝ) • x₂ ∈ s :=
    hf.1 hx₁ hx₂ (by norm_num) (by norm_num) (by norm_num)
  have hstrict := hf.2 hx₁ hx₂ hne (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have hle₁ : f x₁ ≤ f ((1 / 2 : ℝ) • x₁ + (1 / 2 : ℝ) • x₂) := hmin₁ hmid_mem
  have hle₂ : f x₂ ≤ f ((1 / 2 : ℝ) • x₁ + (1 / 2 : ℝ) • x₂) := hmin₂ hmid_mem
  simp only [smul_eq_mul] at hstrict
  linarith

/-- Any two minimizers of an `m`-strongly convex function `f` (`0 < m`) on `s` coincide. -/
theorem eq_of_isMinOn_of_strongConvexOn {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {s : Set H} {m : ℝ} {f : H → ℝ} {x₁ x₂ : H} (hm : 0 < m) (hf : StrongConvexOn s m f)
    (hx₁ : x₁ ∈ s) (hmin₁ : IsMinOn f s x₁) (hx₂ : x₂ ∈ s) (hmin₂ : IsMinOn f s x₂) :
    x₁ = x₂ :=
  eq_of_isMinOn_of_strictConvexOn (hf.strictConvexOn hm) hx₁ hmin₁ hx₂ hmin₂

/-- On a finite-dimensional real inner product space `H`, every constrained sublevel set
`{y ∈ s | f y ≤ c}` of a continuous `m`-strongly convex function (`0 < m`) on a closed set `s` is
compact, requiring no interior point in `s`. -/
theorem isCompact_sublevel_of_strongConvexOn_closed {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] {s : Set H} {m : ℝ} {f : H → ℝ}
    (hs : IsClosed s) (hm : 0 < m) (hf : StrongConvexOn s m f) (hcont : ContinuousOn f s)
    (c : ℝ) : IsCompact {y ∈ s | f y ≤ c} := by
  rcases {y ∈ s | f y ≤ c}.eq_empty_or_nonempty with hL | ⟨x₀, hx₀s, _⟩
  · rw [hL]
    exact isCompact_empty
  · let φ : H → ℝ := fun y ↦ f y - m / 2 * ‖y‖ ^ 2
    have hφ : ConvexOn ℝ s φ := strongConvexOn_iff_convex.mp hf
    have hφ_cont : ContinuousOn φ s :=
      hcont.sub (continuous_const.mul (continuous_norm.pow 2)).continuousOn
    let K : Set H := s ∩ Metric.closedBall x₀ 1
    have hK_compact : IsCompact K :=
      (isCompact_closedBall x₀ 1).of_isClosed_subset
        (hs.inter Metric.isClosed_closedBall) inter_subset_right
    obtain ⟨B, hB⟩ := hK_compact.bddAbove_image
      (continuous_abs.comp_continuousOn (hφ_cont.mono inter_subset_left))
    have hx₀K : x₀ ∈ K := ⟨hx₀s, Metric.mem_closedBall_self zero_le_one⟩
    have hB0 : 0 ≤ B := (abs_nonneg (φ x₀)).trans (hB (mem_image_of_mem _ hx₀K))
    let A : ℝ := B + |φ x₀|
    have hA0 : 0 ≤ A := by positivity
    have hlin : ∀ y ∈ s, φ x₀ - A * (‖y - x₀‖ + 1) ≤ φ y := fun y hys ↦ by
      by_cases hy1 : ‖y - x₀‖ ≤ 1
      · have hyK : y ∈ K := ⟨hys, by simpa [Metric.mem_closedBall, dist_eq_norm] using hy1⟩
        have hyB : |φ y| ≤ B := hB (mem_image_of_mem _ hyK)
        linarith [mul_nonneg hA0 (norm_nonneg (y - x₀)), (abs_le.mp hyB).1, le_abs_self (φ x₀)]
      · push Not at hy1
        have hr_pos : 0 < ‖y - x₀‖ := zero_lt_one.trans hy1
        let t : ℝ := ‖y - x₀‖⁻¹
        have ht_pos : 0 ≤ t := inv_nonneg.mpr hr_pos.le
        have h1t : 0 ≤ 1 - t := sub_nonneg.mpr (inv_le_one_of_one_le₀ hy1.le)
        let z : H := (1 - t) • x₀ + t • y
        have hz_s : z ∈ s := hφ.1 hx₀s hys h1t ht_pos (sub_add_cancel 1 t)
        have hz_sub : z - x₀ = t • (y - x₀) := by
          dsimp only [z]
          rw [sub_smul, one_smul, smul_sub]
          abel
        have hzK : z ∈ K := by
          refine ⟨hz_s, ?_⟩
          rw [Metric.mem_closedBall, dist_eq_norm, hz_sub, norm_smul, Real.norm_of_nonneg ht_pos]
          exact le_of_eq (inv_mul_cancel₀ hr_pos.ne')
        have hzB : |φ z| ≤ B := hB (mem_image_of_mem _ hzK)
        have hconv := hφ.2 hx₀s hys h1t ht_pos (sub_add_cancel 1 t)
        change φ z ≤ (1 - t) * φ x₀ + t * φ y at hconv
        have hmul := mul_le_mul_of_nonneg_left hconv hr_pos.le
        have hrhs : ‖y - x₀‖ * ((1 - t) * φ x₀ + t * φ y) = (‖y - x₀‖ - 1) * φ x₀ + φ y := by
          dsimp only [t]
          field_simp
        rw [hrhs] at hmul
        have h1 : -(B * ‖y - x₀‖) ≤ ‖y - x₀‖ * φ z := by nlinarith [(abs_le.mp hzB).1]
        have h2 : ‖y - x₀‖ * φ x₀ ≤ |φ x₀| * ‖y - x₀‖ := by nlinarith [le_abs_self (φ x₀)]
        dsimp only [A]
        linarith
    let C₀ : ℝ := max (c - φ x₀ + A * (‖x₀‖ + 1) + A ^ 2 / m) 0
    let R : ℝ := 1 + C₀ / (m / 4)
    have hL_sub : {y ∈ s | f y ≤ c} ⊆ Metric.closedBall (0 : H) R := fun y ⟨hys, hyc⟩ ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]
      have hcomp : A * ‖y‖ ≤ m / 4 * ‖y‖ ^ 2 + A ^ 2 / m := by
        have hnn : 0 ≤ m / 4 * (‖y‖ - 2 * A / m) ^ 2 := by positivity
        have hsq : m / 4 * (‖y‖ - 2 * A / m) ^ 2 = m / 4 * ‖y‖ ^ 2 - A * ‖y‖ + A ^ 2 / m := by
          field_simp
          ring
        linarith
      have hf_eq : f y = φ y + m / 2 * ‖y‖ ^ 2 := by simp [φ]
      have htri : A * ‖y - x₀‖ ≤ A * ‖y‖ + A * ‖x₀‖ := by
        nlinarith [norm_sub_le y x₀]
      have hq : m / 4 * ‖y‖ ^ 2 ≤ C₀ :=
        (by linarith [hlin y hys] :
          m / 4 * ‖y‖ ^ 2 ≤ c - φ x₀ + A * (‖x₀‖ + 1) + A ^ 2 / m).trans (le_max_left _ _)
      have hnorm_sq : ‖y‖ ^ 2 ≤ C₀ / (m / 4) := (le_div_iff₀ (by positivity)).mpr (by linarith)
      have hnorm_le : ‖y‖ ≤ 1 + ‖y‖ ^ 2 := by
        rcases le_or_gt ‖y‖ 1 with h1 | h1 <;> [linarith [sq_nonneg ‖y‖]; nlinarith]
      dsimp only [R]
      linarith
    have hL_closed : IsClosed {y ∈ s | f y ≤ c} :=
      hcont.preimage_isClosed_of_isClosed hs isClosed_Iic
    exact (isCompact_closedBall (0 : H) R).of_isClosed_subset hL_closed hL_sub

end ConstrainedStrongConvexity

/-! ### 2. Block Coordinate Insertion, Feasible Slices, and Exact Trajectories -/

section BlockPure

variable {ι : Type*} {E : ι → Type*}

/-- Block coordinate insertion on `PiLp 2 E`, replacing the `i`-th coordinate of `x` with `u : E i`
without requiring a `[DecidableEq ι]` binder. -/
@[expose] noncomputable def blockInsert (x : PiLp 2 E) (i : ι) (u : E i) : PiLp 2 E :=
  WithLp.toLp 2 (@Function.update ι E (Classical.decEq ι) x.ofLp i u)

/-- Unfolding identity for `PaperLib.Optimization.blockInsert`. -/
theorem blockInsert_def (x : PiLp 2 E) (i : ι) (u : E i) :
    blockInsert x i u =
      WithLp.toLp 2 (@Function.update ι E (Classical.decEq ι) x.ofLp i u) := rfl

@[simp, grind =]
theorem blockInsert_same (x : PiLp 2 E) (i : ι) (u : E i) :
    blockInsert x i u i = u :=
  @Function.update_self ι E (Classical.decEq ι) i u x.ofLp

@[simp, grind =]
theorem blockInsert_ne {x : PiLp 2 E} {i j : ι} {u : E i} (h : j ≠ i) :
    blockInsert x i u j = x j :=
  @Function.update_of_ne ι E (Classical.decEq ι) j i h u x.ofLp

@[simp, grind =]
theorem blockInsert_self (x : PiLp 2 E) (i : ι) :
    blockInsert x i (x i) = x := by
  ext j
  by_cases h : j = i
  · subst h; simp
  · simp [h]

@[simp, grind =]
theorem blockInsert_blockInsert_same (x : PiLp 2 E) (i : ι) (u v : E i) :
    blockInsert (blockInsert x i u) i v = blockInsert x i v := by
  ext j
  by_cases h : j = i
  · subst h; simp
  · simp [h]

/-- Feasible slice `{u : E i | blockInsert x i u ∈ S}` of `S ⊆ PiLp 2 E` through `x` along
block `i`. -/
@[expose] def blockSlice (S : Set (PiLp 2 E)) (x : PiLp 2 E) (i : ι) : Set (E i) :=
  {u : E i | blockInsert x i u ∈ S}

/-- Unfolding identity for `PaperLib.Optimization.blockSlice`. -/
theorem blockSlice_def (S : Set (PiLp 2 E)) (x : PiLp 2 E) (i : ι) :
    blockSlice S x i = {u : E i | blockInsert x i u ∈ S} := rfl

@[simp, grind =]
theorem mem_blockSlice_iff {S : Set (PiLp 2 E)} {x : PiLp 2 E} {i : ι} {u : E i} :
    u ∈ blockSlice S x i ↔ blockInsert x i u ∈ S := Iff.rfl

/-- If `x ∈ S`, then its `i`-th coordinate `x i` belongs to `blockSlice S x i`. -/
theorem self_mem_blockSlice {S : Set (PiLp 2 E)} {x : PiLp 2 E} (hx : x ∈ S) (i : ι) :
    x i ∈ blockSlice S x i := by
  simpa using hx

@[simp]
theorem blockSlice_blockInsert_same (S : Set (PiLp 2 E)) (x : PiLp 2 E) (i : ι) (u : E i) :
    blockSlice S (blockInsert x i u) i = blockSlice S x i := by
  ext v
  simp

@[simp]
theorem blockSlice_univ (x : PiLp 2 E) (i : ι) :
    blockSlice Set.univ x i = Set.univ := by
  ext v
  simp

/-- For a separable Cartesian product `S = {z | ∀ j, z j ∈ X j}` and `x ∈ S`, the `i`-th block
slice equals `X i`. -/
theorem blockSlice_pi_eq {S : Set (PiLp 2 E)} {X : ∀ j, Set (E j)}
    (hS : S = {z : PiLp 2 E | ∀ j, z j ∈ X j}) {x : PiLp 2 E} (hx : x ∈ S) (i : ι) :
    blockSlice S x i = X i := by
  subst hS
  ext u
  simp only [mem_blockSlice_iff, Set.mem_ofPred_eq]
  refine ⟨fun h ↦ by simpa using h i, fun hu j ↦ ?_⟩
  by_cases hji : j = i
  · subst hji; simpa using hu
  · simpa [hji] using hx j

/-- Block-coordinate (Nash) minimum of `f` on `S`: `x ∈ S` and for each block `i`, `x i` minimizes
`u ↦ f (blockInsert x i u)` over `blockSlice S x i`. -/
@[expose] def IsBlockCoordMinOn (f : PiLp 2 E → ℝ) (S : Set (PiLp 2 E)) (x : PiLp 2 E) : Prop :=
  x ∈ S ∧ ∀ i : ι, IsMinOn (fun u ↦ f (blockInsert x i u)) (blockSlice S x i) (x i)

/-- Unfolding identity for `PaperLib.Optimization.IsBlockCoordMinOn`. -/
theorem isBlockCoordMinOn_def (f : PiLp 2 E → ℝ) (S : Set (PiLp 2 E)) (x : PiLp 2 E) :
    IsBlockCoordMinOn f S x =
      (x ∈ S ∧ ∀ i : ι, IsMinOn (fun u ↦ f (blockInsert x i u)) (blockSlice S x i) (x i)) := rfl

@[grind =]
theorem isBlockCoordMinOn_iff {f : PiLp 2 E → ℝ} {S : Set (PiLp 2 E)} {x : PiLp 2 E} :
    IsBlockCoordMinOn f S x ↔
      x ∈ S ∧ ∀ i : ι, IsMinOn (fun u ↦ f (blockInsert x i u)) (blockSlice S x i) (x i) :=
  Iff.rfl

/-- Every global minimizer of `f` on `S` is a block-coordinate minimum on `S`. -/
theorem isBlockCoordMinOn_of_isMinOn {f : PiLp 2 E → ℝ} {S : Set (PiLp 2 E)} {x : PiLp 2 E}
    (hx : x ∈ S) (hmin : IsMinOn f S x) :
    IsBlockCoordMinOn f S x :=
  ⟨hx, fun i u hu ↦ by simpa using hmin hu⟩

/-- Exact block-coordinate trajectory `x : ℕ → PiLp 2 E` for `(f, S, sched)`: `x 0 ∈ S` and each
step `x (k + 1)` updates block `sched k` to a minimizer over `blockSlice S (x k) (sched k)`. -/
@[expose] def IsExactBlockSeq (f : PiLp 2 E → ℝ) (S : Set (PiLp 2 E))
    (sched : ℕ → ι) (x : ℕ → PiLp 2 E) : Prop :=
  x 0 ∈ S ∧ ∀ k : ℕ, ∃ u ∈ blockSlice S (x k) (sched k),
    x (k + 1) = blockInsert (x k) (sched k) u ∧
      IsMinOn (fun v ↦ f (blockInsert (x k) (sched k) v)) (blockSlice S (x k) (sched k)) u

/-- Unfolding identity for `PaperLib.Optimization.IsExactBlockSeq`. -/
theorem isExactBlockSeq_def (f : PiLp 2 E → ℝ) (S : Set (PiLp 2 E))
    (sched : ℕ → ι) (x : ℕ → PiLp 2 E) :
    IsExactBlockSeq f S sched x =
      (x 0 ∈ S ∧ ∀ k : ℕ, ∃ u ∈ blockSlice S (x k) (sched k),
        x (k + 1) = blockInsert (x k) (sched k) u ∧
          IsMinOn (fun v ↦ f (blockInsert (x k) (sched k) v)) (blockSlice S (x k) (sched k)) u) :=
  rfl

@[grind =]
theorem isExactBlockSeq_iff {f : PiLp 2 E → ℝ} {S : Set (PiLp 2 E)}
    {sched : ℕ → ι} {x : ℕ → PiLp 2 E} :
    IsExactBlockSeq f S sched x ↔
      x 0 ∈ S ∧ ∀ k : ℕ, ∃ u ∈ blockSlice S (x k) (sched k),
        x (k + 1) = blockInsert (x k) (sched k) u ∧
          IsMinOn (fun v ↦ f (blockInsert (x k) (sched k) v)) (blockSlice S (x k) (sched k)) u :=
  Iff.rfl

/-- Feasibility invariance along any exact block-coordinate trajectory: `x k ∈ S` for all `k`. -/
theorem mem_of_isExactBlockSeq {f : PiLp 2 E → ℝ} {S : Set (PiLp 2 E)}
    {sched : ℕ → ι} {x : ℕ → PiLp 2 E} (hx : IsExactBlockSeq f S sched x) :
    ∀ k : ℕ, x k ∈ S
  | 0 => hx.1
  | k + 1 => by
      obtain ⟨u, hu, hxeq, -⟩ := hx.2 k
      exact hxeq ▸ hu

/-- Single-step monotonic objective decrease `f (x (k + 1)) ≤ f (x k)` along any exact
block-coordinate trajectory. -/
theorem cost_succ_le_of_isExactBlockSeq {f : PiLp 2 E → ℝ} {S : Set (PiLp 2 E)}
    {sched : ℕ → ι} {x : ℕ → PiLp 2 E} (hx : IsExactBlockSeq f S sched x) (k : ℕ) :
    f (x (k + 1)) ≤ f (x k) := by
  obtain ⟨u, _, hxeq, hmin⟩ := hx.2 k
  have hself : x k (sched k) ∈ blockSlice S (x k) (sched k) :=
    self_mem_blockSlice (mem_of_isExactBlockSeq hx k) (sched k)
  have hle : f (blockInsert (x k) (sched k) u) ≤
      f (blockInsert (x k) (sched k) (x k (sched k))) := hmin hself
  rwa [← hxeq, blockInsert_self] at hle

/-- The objective sequence `k ↦ f (x k)` is antitone along any exact block-coordinate trajectory. -/
theorem antitone_of_isExactBlockSeq {f : PiLp 2 E → ℝ} {S : Set (PiLp 2 E)}
    {sched : ℕ → ι} {x : ℕ → PiLp 2 E} (hx : IsExactBlockSeq f S sched x) :
    Antitone (fun k ↦ f (x k)) :=
  antitone_nat_of_succ_le (cost_succ_le_of_isExactBlockSeq hx)

/-- Every block-coordinate minimum `x` on `S` generates a constant exact block-coordinate
trajectory under any schedule `sched`. -/
theorem isExactBlockSeq_const_of_isBlockCoordMinOn {f : PiLp 2 E → ℝ} {S : Set (PiLp 2 E)}
    {x : PiLp 2 E} (hx : IsBlockCoordMinOn f S x) (sched : ℕ → ι) :
    IsExactBlockSeq f S sched (fun _ ↦ x) :=
  ⟨hx.1, fun k ↦ ⟨x (sched k), self_mem_blockSlice hx.1 (sched k),
    (blockInsert_self x (sched k)).symm, hx.2 (sched k)⟩⟩

/-- Canonical single-step exact block-coordinate operator updating coordinate `i` of `x` to the
unique minimizer of `v ↦ f (blockInsert x i v)` over `blockSlice S x i` when one exists, and
returning `x` off-domain. -/
@[expose] noncomputable def exactBlockStep (f : PiLp 2 E → ℝ) (S : Set (PiLp 2 E))
    (i : ι) (x : PiLp 2 E) : PiLp 2 E := by
  classical
  exact if h : ∃! u : E i, u ∈ blockSlice S x i ∧
      IsMinOn (fun v ↦ f (blockInsert x i v)) (blockSlice S x i) u
    then blockInsert x i h.choose
    else x

/-- Unfolding identity for `PaperLib.Optimization.exactBlockStep`. -/
theorem exactBlockStep_def (f : PiLp 2 E → ℝ) (S : Set (PiLp 2 E))
    (i : ι) (x : PiLp 2 E) :
    exactBlockStep f S i x = (by
      classical
      exact if h : ∃! u : E i, u ∈ blockSlice S x i ∧
          IsMinOn (fun v ↦ f (blockInsert x i v)) (blockSlice S x i) u
        then blockInsert x i h.choose
        else x) := rfl

@[simp, grind =]
theorem exactBlockStep_ne {f : PiLp 2 E → ℝ} {S : Set (PiLp 2 E)} {i j : ι} {x : PiLp 2 E}
    (h : j ≠ i) : exactBlockStep f S i x j = x j := by
  classical
  rw [exactBlockStep_def]
  split_ifs with hex
  · exact blockInsert_ne h
  · rfl

private lemma exactBlockStep_spec_of_existsUnique {f : PiLp 2 E → ℝ} {S : Set (PiLp 2 E)}
    {i : ι} {x : PiLp 2 E}
    (hex : ∃! u : E i, u ∈ blockSlice S x i ∧
      IsMinOn (fun v ↦ f (blockInsert x i v)) (blockSlice S x i) u) :
    exactBlockStep f S i x ∈ S ∧
      exactBlockStep f S i x = blockInsert x i (exactBlockStep f S i x i) ∧
      IsMinOn (fun v ↦ f (blockInsert x i v)) (blockSlice S x i) (exactBlockStep f S i x i) := by
  classical
  have hstep : exactBlockStep f S i x = blockInsert x i hex.choose := by
    rw [exactBlockStep_def]
    simp only [hex, ↓reduceDIte]
  have hchoose := hex.choose_spec.1
  have hcoord : exactBlockStep f S i x i = hex.choose := by
    rw [hstep, blockInsert_same]
  exact ⟨hstep ▸ hchoose.1, hcoord ▸ hstep, hcoord ▸ hchoose.2⟩

private lemma exactBlockStep_eq_blockInsert_iff_of_existsUnique {f : PiLp 2 E → ℝ}
    {S : Set (PiLp 2 E)} {i : ι} {x : PiLp 2 E}
    (hex : ∃! u : E i, u ∈ blockSlice S x i ∧
      IsMinOn (fun v ↦ f (blockInsert x i v)) (blockSlice S x i) u) (u : E i) :
    exactBlockStep f S i x = blockInsert x i u ↔
      u ∈ blockSlice S x i ∧ IsMinOn (fun v ↦ f (blockInsert x i v)) (blockSlice S x i) u := by
  classical
  have hstep : exactBlockStep f S i x = blockInsert x i hex.choose := by
    rw [exactBlockStep_def]
    simp only [hex, ↓reduceDIte]
  refine ⟨fun h ↦ ?_, fun hu ↦ ?_⟩
  · have hueq : hex.choose = u := by
      have hcoord := congr_arg (fun z : PiLp 2 E ↦ z i) (hstep.symm.trans h)
      simpa using hcoord
    exact hueq ▸ hex.choose_spec.1
  · exact hstep.trans (congr_arg (blockInsert x i) (hex.unique hex.choose_spec.1 hu))

/-- Canonical exact block-coordinate sequence defined recursively from `x₀` by iterating
`exactBlockStep` along `sched`. -/
@[expose] noncomputable def exactBlockSeq (f : PiLp 2 E → ℝ) (S : Set (PiLp 2 E))
    (sched : ℕ → ι) (x₀ : PiLp 2 E) : ℕ → PiLp 2 E
  | 0 => x₀
  | k + 1 => exactBlockStep f S (sched k) (exactBlockSeq f S sched x₀ k)

@[simp, grind =]
theorem exactBlockSeq_zero (f : PiLp 2 E → ℝ) (S : Set (PiLp 2 E))
    (sched : ℕ → ι) (x₀ : PiLp 2 E) :
    exactBlockSeq f S sched x₀ 0 = x₀ := rfl

@[simp, grind =]
theorem exactBlockSeq_succ (f : PiLp 2 E → ℝ) (S : Set (PiLp 2 E))
    (sched : ℕ → ι) (x₀ : PiLp 2 E) (k : ℕ) :
    exactBlockSeq f S sched x₀ (k + 1) =
      exactBlockStep f S (sched k) (exactBlockSeq f S sched x₀ k) := rfl

end BlockPure

/-! ### 3. Topological, Convex, and Isometric Coordinate Embedding APIs -/

section BlockTopology

variable {ι : Type*} {E : ι → Type*} [∀ i, TopologicalSpace (E i)]

/-- Continuity of `u ↦ blockInsert x i u` for fixed ambient vector `x`. -/
theorem continuous_blockInsert (x : PiLp 2 E) (i : ι) :
    Continuous (blockInsert x i) := by
  refine (PiLp.continuous_toLp 2 E).comp (continuous_pi fun j ↦ ?_)
  by_cases h : j = i
  · subst h
    have hfn : (fun u : E j ↦ @Function.update ι E (Classical.decEq ι) x.ofLp j u j) = id :=
      funext fun u ↦ @Function.update_self ι E (Classical.decEq ι) j u x.ofLp
    rw [hfn]
    exact continuous_id
  · have hfn : (fun u : E i ↦ @Function.update ι E (Classical.decEq ι) x.ofLp i u j) =
        fun _ ↦ x j :=
      funext fun u ↦ @Function.update_of_ne ι E (Classical.decEq ι) j i h u x.ofLp
    rw [hfn]
    exact continuous_const

/-- Continuity of `x ↦ blockInsert x i u` for fixed coordinate value `u : E i`. -/
theorem continuous_blockInsert_left (i : ι) (u : E i) :
    Continuous (fun x : PiLp 2 E ↦ blockInsert x i u) := by
  refine (PiLp.continuous_toLp 2 E).comp (continuous_pi fun j ↦ ?_)
  by_cases h : j = i
  · subst h
    have hfn : (fun x : PiLp 2 E ↦ @Function.update ι E (Classical.decEq ι) x.ofLp j u j) =
        fun _ ↦ u :=
      funext fun x ↦ @Function.update_self ι E (Classical.decEq ι) j u x.ofLp
    rw [hfn]
    exact continuous_const
  · have hfn : (fun x : PiLp 2 E ↦ @Function.update ι E (Classical.decEq ι) x.ofLp i u j) =
        fun x : PiLp 2 E ↦ x j :=
      funext fun x ↦ @Function.update_of_ne ι E (Classical.decEq ι) j i h u x.ofLp
    rw [hfn]
    exact PiLp.continuous_apply 2 E j

/-- Closedness of `S ⊆ PiLp 2 E` passes to every block slice `blockSlice S x i`. -/
theorem isClosed_blockSlice {S : Set (PiLp 2 E)} (hS : IsClosed S) (x : PiLp 2 E) (i : ι) :
    IsClosed (blockSlice S x i) :=
  hS.preimage (continuous_blockInsert x i)

end BlockTopology

section BlockConvex

variable {ι : Type*} {E : ι → Type*} [∀ i, SeminormedAddCommGroup (E i)] [∀ i, Module ℝ (E i)]

/-- Convexity of `S ⊆ PiLp 2 E` passes to every block slice `blockSlice S x i`. -/
theorem convex_blockSlice_of_convex {S : Set (PiLp 2 E)} (hS : Convex ℝ S) (x : PiLp 2 E)
    (i : ι) : Convex ℝ (blockSlice S x i) := by
  intro u₁ hu₁ u₂ hu₂ a b ha hb hab
  have hcomb : blockInsert x i (a • u₁ + b • u₂) =
      a • blockInsert x i u₁ + b • blockInsert x i u₂ := by
    ext j
    by_cases hji : j = i
    · subst hji; simp
    · simp only [PiLp.add_apply, PiLp.smul_apply, blockInsert_ne hji, ← add_smul, hab, one_smul]
  rw [mem_blockSlice_iff, hcomb]
  exact hS hu₁ hu₂ ha hb hab

end BlockConvex

section BlockEmbed

variable {ι : Type*} [Fintype ι] {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]

/-- Isometric norm identity for single-block insertion relative to `x`. -/
theorem norm_blockInsert_sub_self (x : PiLp 2 E) (i : ι) (u : E i) :
    ‖blockInsert x i u - x‖ = ‖u - x i‖ := by
  have hsq : ‖blockInsert x i u - x‖ ^ 2 = ‖u - x i‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [hji]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Isometric norm identity between two insertions at the same block `i`. -/
theorem norm_blockInsert_sub_blockInsert_same (x : PiLp 2 E) (i : ι) (u v : E i) :
    ‖blockInsert x i u - blockInsert x i v‖ = ‖u - v‖ := by
  calc
    ‖blockInsert x i u - blockInsert x i v‖
      = ‖blockInsert (blockInsert x i v) i u - blockInsert x i v‖ := by
          rw [blockInsert_blockInsert_same]
    _ = ‖u - blockInsert x i v i‖ := norm_blockInsert_sub_self (blockInsert x i v) i u
    _ = ‖u - v‖ := by rw [blockInsert_same]

variable [∀ i, NormedSpace ℝ (E i)]

variable (E) in
/-- Continuous linear isometric embedding of the `i`-th coordinate block `E i` into `PiLp 2 E`,
sending `u` to `blockInsert 0 i u` without requiring `[DecidableEq ι]`. -/
@[expose] noncomputable def blockEmbedCLM (i : ι) : E i →L[ℝ] PiLp 2 E :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ blockInsert 0 i u
      map_add' := fun u v ↦ by
        ext j
        by_cases h : j = i
        · subst h; simp
        · simp [h]
      map_smul' := fun c u ↦ by
        ext j
        by_cases h : j = i
        · subst h; simp
        · simp [h] }
    1
    (fun u ↦ by
      have hnorm : ‖blockInsert (0 : PiLp 2 E) i u‖ = ‖u‖ := by
        simpa using norm_blockInsert_sub_self (0 : PiLp 2 E) i u
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [hnorm, one_mul])

/-- Evaluation of `PaperLib.Optimization.blockEmbedCLM` as `blockInsert 0 i u`. -/
theorem blockEmbedCLM_apply (i : ι) (u : E i) :
    blockEmbedCLM E i u = blockInsert 0 i u := rfl

@[simp, grind =]
theorem blockEmbedCLM_same (i : ι) (u : E i) :
    blockEmbedCLM E i u i = u :=
  blockInsert_same 0 i u

@[simp, grind =]
theorem blockEmbedCLM_ne {i j : ι} {u : E i} (h : j ≠ i) :
    blockEmbedCLM E i u j = 0 := by
  rw [blockEmbedCLM_apply, blockInsert_ne h, PiLp.zero_apply]

/-- `blockEmbedCLM E i` preserves norms isometrically. -/
theorem norm_blockEmbedCLM_apply (i : ι) (u : E i) :
    ‖blockEmbedCLM E i u‖ = ‖u‖ := by
  simpa [blockEmbedCLM_apply] using norm_blockInsert_sub_self (0 : PiLp 2 E) i u

/-- Affine decomposition of `blockInsert x i u` via `blockEmbedCLM E i`. -/
theorem blockInsert_eq_add_blockEmbedCLM (x : PiLp 2 E) (i : ι) (u : E i) :
    blockInsert x i u = x + blockEmbedCLM E i (u - x i) := by
  ext j
  by_cases h : j = i
  · subst h; simp
  · simp [h]

/-- Multi-block orthogonal telescoping decomposition of `y - x` in `PiLp 2 E`. -/
theorem sum_blockEmbedCLM_sub (x y : PiLp 2 E) :
    ∑ i, blockEmbedCLM E i (y i - x i) = y - x := by
  ext j
  have hsum : (∑ i, blockEmbedCLM E i (y i - x i)) j =
      ∑ i, blockEmbedCLM E i (y i - x i) j :=
    map_sum (PiLp.projₗ 2 (𝕜 := ℝ) (β := E) j)
      (fun i ↦ blockEmbedCLM E i (y i - x i)) Finset.univ
  rw [hsum, Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    exact blockEmbedCLM_ne hij.symm
  · intro hj
    exact absurd (Finset.mem_univ j) hj

/-- Fréchet derivative of `blockInsert x i` at `u : E i` is `blockEmbedCLM E i`. -/
theorem hasFDerivAt_blockInsert (x : PiLp 2 E) (i : ι) (u : E i) :
    HasFDerivAt (blockInsert x i) (blockEmbedCLM E i) u := by
  have heq : blockInsert x i = fun v ↦ (x - blockEmbedCLM E i (x i)) + blockEmbedCLM E i v := by
    ext v j
    rw [blockInsert_eq_add_blockEmbedCLM, map_sub]
    simp only [PiLp.add_apply, PiLp.sub_apply]
    abel
  rw [heq]
  exact ((blockEmbedCLM E i).hasFDerivAt).const_add (x - blockEmbedCLM E i (x i))

end BlockEmbed

/-! ### 4. Canonical Exact Block Step and Sequence Specifications on Complete Hilbert Blocks -/

section CanonicalExactBlock

variable {ι : Type*} {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]

/-- Under slice `m`-strong convexity (`0 < m`), `exactBlockStep` fixes every block-coordinate
minimum `x` on `S`. -/
theorem exactBlockStep_eq_self_of_isBlockCoordMinOn [∀ i, NormedSpace ℝ (E i)]
    {f : PiLp 2 E → ℝ} {S : Set (PiLp 2 E)} {x : PiLp 2 E} {i : ι} {m : ℝ}
    (hm : 0 < m) (hsc : StrongConvexOn (blockSlice S x i) m (fun u ↦ f (blockInsert x i u)))
    (hx : IsBlockCoordMinOn f S x) :
    exactBlockStep f S i x = x := by
  have hmem : x i ∈ blockSlice S x i := self_mem_blockSlice hx.1 i
  have hex : ∃! u : E i, u ∈ blockSlice S x i ∧
      IsMinOn (fun v ↦ f (blockInsert x i v)) (blockSlice S x i) u :=
    ⟨x i, ⟨hmem, hx.2 i⟩, fun v ⟨hv, hmin_v⟩ ↦
      eq_of_isMinOn_of_strongConvexOn hm hsc hv hmin_v hmem (hx.2 i)⟩
  calc
    exactBlockStep f S i x = blockInsert x i (x i) :=
      (exactBlockStep_eq_blockInsert_iff_of_existsUnique hex (x i)).mpr ⟨hmem, hx.2 i⟩
    _ = x := blockInsert_self x i

/-- Under slice `m`-strong convexity (`0 < m`), every exact block-coordinate trajectory `x` with
`x 0 = x₀` coincides with `exactBlockSeq f S sched x₀`. -/
theorem eq_exactBlockSeq_of_isExactBlockSeq [∀ i, NormedSpace ℝ (E i)]
    {f : PiLp 2 E → ℝ} {S : Set (PiLp 2 E)}
    {sched : ℕ → ι} {x₀ : PiLp 2 E} {m : ℝ} (hm : 0 < m)
    (hsc : ∀ z ∈ S, ∀ i : ι, StrongConvexOn (blockSlice S z i) m (fun u ↦ f (blockInsert z i u)))
    {x : ℕ → PiLp 2 E} (hx : IsExactBlockSeq f S sched x) (hx₀ : x 0 = x₀) :
    x = exactBlockSeq f S sched x₀ := by
  ext k j
  suffices hk : ∀ n : ℕ, x n = exactBlockSeq f S sched x₀ n by rw [hk k]
  intro n
  induction n with
  | zero => exact hx₀
  | succ n ih =>
      obtain ⟨u, hu, hx_succ, hmin⟩ := hx.2 n
      have hxn : x n ∈ S := mem_of_isExactBlockSeq hx n
      have hsc_n := hsc (x n) hxn (sched n)
      have hex : ∃! v : E (sched n), v ∈ blockSlice S (x n) (sched n) ∧
          IsMinOn (fun w ↦ f (blockInsert (x n) (sched n) w))
            (blockSlice S (x n) (sched n)) v :=
        ⟨u, ⟨hu, hmin⟩, fun v ⟨hv, hmin_v⟩ ↦
          eq_of_isMinOn_of_strongConvexOn hm hsc_n hv hmin_v hu hmin⟩
      have hstep : exactBlockStep f S (sched n) (x n) = blockInsert (x n) (sched n) u :=
        (exactBlockStep_eq_blockInsert_iff_of_existsUnique hex u).mpr ⟨hu, hmin⟩
      rw [exactBlockSeq_succ, ← ih, hstep, hx_succ]

/-- Under slice `m`-strong convexity (`0 < m`) at a block-coordinate minimum `x`, `exactBlockSeq`
initialized at `x` stays constant at `x` for every schedule `sched`. -/
theorem exactBlockSeq_eq_const_of_isBlockCoordMinOn [∀ i, NormedSpace ℝ (E i)]
    {f : PiLp 2 E → ℝ} {S : Set (PiLp 2 E)} {x : PiLp 2 E} {m : ℝ}
    (hm : 0 < m)
    (hsc : ∀ i : ι, StrongConvexOn (blockSlice S x i) m (fun u ↦ f (blockInsert x i u)))
    (hx : IsBlockCoordMinOn f S x) (sched : ℕ → ι) :
    exactBlockSeq f S sched x = fun _ ↦ x := by
  funext k
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [exactBlockSeq_succ, ih]
      exact exactBlockStep_eq_self_of_isBlockCoordMinOn hm (hsc (sched k)) hx

variable [∀ i, InnerProductSpace ℝ (E i)]

private lemma existsUnique_slice_isMinOn
    {f : PiLp 2 E → ℝ} {S : Set (PiLp 2 E)} {i : ι} [CompleteSpace (E i)]
    {x : PiLp 2 E} {m : ℝ} (hS : IsClosed S) (hx : x ∈ S) (hm : 0 < m)
    (hsc : StrongConvexOn (blockSlice S x i) m (fun u ↦ f (blockInsert x i u)))
    (hlsc : LowerSemicontinuousOn f S) :
    ∃! u : E i, u ∈ blockSlice S x i ∧
      IsMinOn (fun v ↦ f (blockInsert x i v)) (blockSlice S x i) u :=
  PaperLib.Optimization.existsUnique_isMinOn_of_strongConvexOn_closed
    (isClosed_blockSlice hS x i) ⟨x i, self_mem_blockSlice hx i⟩ hm hsc
    (hlsc.comp (continuous_blockInsert x i).continuousOn fun _ hu ↦ hu)

/-- Specification of `exactBlockStep` on a complete Hilbert block under `LowerSemicontinuousOn f S`
and slice `m`-strong convexity (`0 < m`). -/
theorem exactBlockStep_spec_of_lowerSemicontinuousOn
    {f : PiLp 2 E → ℝ} {S : Set (PiLp 2 E)} {i : ι} [CompleteSpace (E i)]
    {x : PiLp 2 E} {m : ℝ} (hS : IsClosed S) (hx : x ∈ S) (hm : 0 < m)
    (hsc : StrongConvexOn (blockSlice S x i) m (fun u ↦ f (blockInsert x i u)))
    (hlsc : LowerSemicontinuousOn f S) :
    exactBlockStep f S i x ∈ S ∧
      exactBlockStep f S i x = blockInsert x i (exactBlockStep f S i x i) ∧
      IsMinOn (fun v ↦ f (blockInsert x i v)) (blockSlice S x i) (exactBlockStep f S i x i) :=
  exactBlockStep_spec_of_existsUnique (existsUnique_slice_isMinOn hS hx hm hsc hlsc)

/-- Specification of `exactBlockStep` under `IsClosed S`, `x ∈ S`, `0 < m`, slice `m`-strong
convexity, and `ContinuousOn f S`: the updated vector lies in `S`, modifies only coordinate `i`,
and minimizes the `i`-th slice objective. -/
theorem exactBlockStep_spec
    {f : PiLp 2 E → ℝ} {S : Set (PiLp 2 E)} {i : ι} [CompleteSpace (E i)]
    {x : PiLp 2 E} {m : ℝ} (hS : IsClosed S) (hx : x ∈ S) (hm : 0 < m)
    (hsc : StrongConvexOn (blockSlice S x i) m (fun u ↦ f (blockInsert x i u)))
    (hcont : ContinuousOn f S) :
    exactBlockStep f S i x ∈ S ∧
      exactBlockStep f S i x = blockInsert x i (exactBlockStep f S i x i) ∧
      IsMinOn (fun v ↦ f (blockInsert x i v)) (blockSlice S x i) (exactBlockStep f S i x i) :=
  exactBlockStep_spec_of_lowerSemicontinuousOn hS hx hm hsc hcont.lowerSemicontinuousOn

/-- Coordinatewise characterization `exactBlockStep f S i x = blockInsert x i u` under slice
`m`-strong convexity (`0 < m`). -/
theorem exactBlockStep_eq_blockInsert_iff
    {f : PiLp 2 E → ℝ} {S : Set (PiLp 2 E)} {i : ι} [CompleteSpace (E i)]
    {x : PiLp 2 E} {m : ℝ} (hS : IsClosed S) (hx : x ∈ S) (hm : 0 < m)
    (hsc : StrongConvexOn (blockSlice S x i) m (fun u ↦ f (blockInsert x i u)))
    (hcont : ContinuousOn f S) (u : E i) :
    exactBlockStep f S i x = blockInsert x i u ↔
      u ∈ blockSlice S x i ∧ IsMinOn (fun v ↦ f (blockInsert x i v)) (blockSlice S x i) u :=
  exactBlockStep_eq_blockInsert_iff_of_existsUnique
    (existsUnique_slice_isMinOn hS hx hm hsc hcont.lowerSemicontinuousOn) u

/-- Full vector characterization `exactBlockStep f S i x = y` under `IsClosed S`, `x ∈ S`, `0 < m`,
slice `m`-strong convexity, and `ContinuousOn f S`. -/
theorem exactBlockStep_eq_iff
    {f : PiLp 2 E → ℝ} {S : Set (PiLp 2 E)} {i : ι} [CompleteSpace (E i)]
    {x : PiLp 2 E} {m : ℝ} (hS : IsClosed S) (hx : x ∈ S) (hm : 0 < m)
    (hsc : StrongConvexOn (blockSlice S x i) m (fun u ↦ f (blockInsert x i u)))
    (hcont : ContinuousOn f S) (y : PiLp 2 E) :
    exactBlockStep f S i x = y ↔
      ∃ u ∈ blockSlice S x i,
        y = blockInsert x i u ∧ IsMinOn (fun v ↦ f (blockInsert x i v)) (blockSlice S x i) u := by
  refine ⟨fun h ↦ ?_, fun ⟨u, hu, hy, hmin⟩ ↦ ?_⟩
  · subst h
    obtain ⟨hmem, hupd, hmin⟩ := exactBlockStep_spec hS hx hm hsc hcont
    exact ⟨exactBlockStep f S i x i, by rwa [mem_blockSlice_iff, ← hupd], hupd, hmin⟩
  · rw [hy, exactBlockStep_eq_blockInsert_iff hS hx hm hsc hcont u]
    exact ⟨hu, hmin⟩

/-- Under `LowerSemicontinuousOn f S` and slice `m`-strong convexity (`0 < m`) on complete Hilbert
blocks, `exactBlockSeq f S sched x₀` is an exact block-coordinate trajectory from `x₀ ∈ S`. -/
theorem isExactBlockSeq_exactBlockSeq_of_lowerSemicontinuousOn [∀ i, CompleteSpace (E i)]
    {f : PiLp 2 E → ℝ} {S : Set (PiLp 2 E)} {sched : ℕ → ι} {x₀ : PiLp 2 E} {m : ℝ}
    (hS : IsClosed S) (hx₀ : x₀ ∈ S) (hm : 0 < m)
    (hsc : ∀ x ∈ S, ∀ i : ι, StrongConvexOn (blockSlice S x i) m (fun u ↦ f (blockInsert x i u)))
    (hlsc : LowerSemicontinuousOn f S) :
    IsExactBlockSeq f S sched (exactBlockSeq f S sched x₀) := by
  have hmem : ∀ k : ℕ, exactBlockSeq f S sched x₀ k ∈ S := by
    intro k
    induction k with
    | zero => exact hx₀
    | succ k ih =>
        exact (exactBlockStep_spec_of_lowerSemicontinuousOn hS ih hm
          (hsc _ ih (sched k)) hlsc).1
  refine ⟨hx₀, fun k ↦ ?_⟩
  have hk := hmem k
  obtain ⟨hs_mem, hupd, hmin⟩ := exactBlockStep_spec_of_lowerSemicontinuousOn hS hk hm
    (hsc _ hk (sched k)) hlsc
  exact ⟨exactBlockSeq f S sched x₀ (k + 1) (sched k),
    by rw [mem_blockSlice_iff]; exact hupd ▸ hs_mem, hupd, hmin⟩

/-- Under `IsClosed S`, `x₀ ∈ S`, `0 < m`, slice `m`-strong convexity, and `ContinuousOn f S`,
`exactBlockSeq f S sched x₀` is an exact block-coordinate trajectory. -/
theorem isExactBlockSeq_exactBlockSeq [∀ i, CompleteSpace (E i)]
    {f : PiLp 2 E → ℝ} {S : Set (PiLp 2 E)} {sched : ℕ → ι} {x₀ : PiLp 2 E} {m : ℝ}
    (hS : IsClosed S) (hx₀ : x₀ ∈ S) (hm : 0 < m)
    (hsc : ∀ x ∈ S, ∀ i : ι, StrongConvexOn (blockSlice S x i) m (fun u ↦ f (blockInsert x i u)))
    (hcont : ContinuousOn f S) :
    IsExactBlockSeq f S sched (exactBlockSeq f S sched x₀) :=
  isExactBlockSeq_exactBlockSeq_of_lowerSemicontinuousOn hS hx₀ hm hsc hcont.lowerSemicontinuousOn

/-- Existence and uniqueness of the exact block-coordinate trajectory starting at `x₀ ∈ S` under
`IsClosed S`, `0 < m`, slice `m`-strong convexity, and `ContinuousOn f S`. -/
theorem existsUnique_isExactBlockSeq [∀ i, CompleteSpace (E i)]
    {f : PiLp 2 E → ℝ} {S : Set (PiLp 2 E)} {sched : ℕ → ι} {x₀ : PiLp 2 E} {m : ℝ}
    (hS : IsClosed S) (hx₀ : x₀ ∈ S) (hm : 0 < m)
    (hsc : ∀ x ∈ S, ∀ i : ι, StrongConvexOn (blockSlice S x i) m (fun u ↦ f (blockInsert x i u)))
    (hcont : ContinuousOn f S) :
    ∃! x : ℕ → PiLp 2 E, x 0 = x₀ ∧ IsExactBlockSeq f S sched x :=
  ⟨exactBlockSeq f S sched x₀,
    ⟨rfl, isExactBlockSeq_exactBlockSeq hS hx₀ hm hsc hcont⟩,
    fun _ ⟨hy₀, hy⟩ ↦ eq_exactBlockSeq_of_isExactBlockSeq hm hsc hy hy₀⟩

end CanonicalExactBlock

/-! ### 5. Two-Dimensional Box-Constrained Benchmark Witness -/

section BenchmarkWitness

/-- Unit hypercube `[-1, 1]²` in `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] def benchmarkBox2D : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | ∀ i : Fin 2, x i ∈ Icc (-1 : ℝ) 1}

/-- Unfolding identity for `PaperLib.Optimization.benchmarkBox2D`. -/
theorem benchmarkBox2D_def :
    benchmarkBox2D = {x : EuclideanSpace ℝ (Fin 2) | ∀ i : Fin 2, x i ∈ Icc (-1 : ℝ) 1} := rfl

@[grind =]
theorem mem_benchmarkBox2D_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ benchmarkBox2D ↔ ∀ i : Fin 2, x i ∈ Icc (-1 : ℝ) 1 := Iff.rfl

/-- Concrete two-dimensional benchmark quadratic `(x 0 - 1/2)² + (x 1 + 1/2)²` on
`EuclideanSpace ℝ (Fin 2)`. -/
@[expose] noncomputable def benchmarkQuad2D (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (x 0 - 1 / 2) ^ 2 + (x 1 + 1 / 2) ^ 2

/-- Unfolding identity for `PaperLib.Optimization.benchmarkQuad2D`. -/
theorem benchmarkQuad2D_def (x : EuclideanSpace ℝ (Fin 2)) :
    benchmarkQuad2D x = (x 0 - 1 / 2) ^ 2 + (x 1 + 1 / 2) ^ 2 := rfl

@[grind =]
theorem benchmarkQuad2D_apply (x : EuclideanSpace ℝ (Fin 2)) :
    benchmarkQuad2D x = (x 0 - 1 / 2) ^ 2 + (x 1 + 1 / 2) ^ 2 := rfl

/-- `benchmarkBox2D` is closed in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isClosed_benchmarkBox2D : IsClosed benchmarkBox2D := by
  have heq : benchmarkBox2D =
      ⋂ i : Fin 2, (fun x : EuclideanSpace ℝ (Fin 2) ↦ x i) ⁻¹' Icc (-1) 1 := by
    ext x; simp [mem_benchmarkBox2D_iff]
  rw [heq]
  exact isClosed_iInter fun i ↦ isClosed_Icc.preimage (PiLp.continuous_apply 2 _ i)

/-- `benchmarkBox2D` is convex in `EuclideanSpace ℝ (Fin 2)`. -/
theorem convex_benchmarkBox2D : Convex ℝ benchmarkBox2D := by
  intro x hx y hy a b ha hb hab i
  exact (convex_Icc (-1 : ℝ) 1) (hx i) (hy i) ha hb hab

/-- `benchmarkQuad2D` is continuous on `EuclideanSpace ℝ (Fin 2)`. -/
theorem continuous_benchmarkQuad2D : Continuous benchmarkQuad2D := by
  have h0 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) := PiLp.continuous_apply 2 _ 0
  have h1 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) := PiLp.continuous_apply 2 _ 1
  exact ((h0.sub continuous_const).pow 2).add ((h1.add continuous_const).pow 2)

/-- Every coordinate slice of `benchmarkQuad2D` over `benchmarkBox2D` is `2`-strongly convex. -/
theorem strongConvexOn_slice_benchmarkQuad2D (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    StrongConvexOn (blockSlice benchmarkBox2D x i) 2
      (fun u : ℝ ↦ benchmarkQuad2D (blockInsert x i u)) := by
  rw [strongConvexOn_iff_convex]
  have hconv_slice : Convex ℝ (blockSlice benchmarkBox2D x i) :=
    convex_blockSlice_of_convex convex_benchmarkBox2D x i
  rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
  · have haff : (fun u : ℝ ↦ benchmarkQuad2D (blockInsert x 0 u) - 2 / 2 * ‖u‖ ^ 2) =
        fun u : ℝ ↦ -u + (1 / 4 + (x 1 + 1 / 2) ^ 2) := by
      ext u
      have hne : (1 : Fin 2) ≠ 0 := by decide
      simp only [benchmarkQuad2D_apply, blockInsert_same, blockInsert_ne hne,
        Real.norm_eq_abs, sq_abs]
      ring
    rw [haff]
    refine ⟨hconv_slice, fun u₁ _ u₂ _ a b _ _ hab ↦ ?_⟩
    simp only [smul_eq_mul]
    linarith [congr_arg (fun t : ℝ ↦ t * (1 / 4 + (x 1 + 1 / 2) ^ 2)) hab]
  · have haff : (fun u : ℝ ↦ benchmarkQuad2D (blockInsert x 1 u) - 2 / 2 * ‖u‖ ^ 2) =
        fun u : ℝ ↦ u + ((x 0 - 1 / 2) ^ 2 + 1 / 4) := by
      ext u
      have hne : (0 : Fin 2) ≠ 1 := by decide
      simp only [benchmarkQuad2D_apply, blockInsert_same, blockInsert_ne hne,
        Real.norm_eq_abs, sq_abs]
      ring
    rw [haff]
    refine ⟨hconv_slice, fun u₁ _ u₂ _ a b _ _ hab ↦ ?_⟩
    simp only [smul_eq_mul]
    linarith [congr_arg (fun t : ℝ ↦ t * ((x 0 - 1 / 2) ^ 2 + 1 / 4)) hab]

/-- On `[-1, 1]²`, `exactBlockStep` along coordinate `0` moves `WithLp.toLp 2 ![0, 0]` uniquely to
`WithLp.toLp 2 ![1 / 2, 0]` with strict cost decrease (`1 / 4 < 1 / 2`). -/
theorem exactBlockStep_benchmarkQuad2D_zero :
    exactBlockStep benchmarkQuad2D benchmarkBox2D 0 (WithLp.toLp 2 ![0, 0]) =
      WithLp.toLp 2 ![1 / 2, 0] ∧
    benchmarkQuad2D (exactBlockStep benchmarkQuad2D benchmarkBox2D 0 (WithLp.toLp 2 ![0, 0])) <
      benchmarkQuad2D (WithLp.toLp 2 ![0, 0]) := by
  let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 0]
  have hx₀ : x₀ ∈ benchmarkBox2D := by
    intro i
    rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;> simp [x₀]
  have htarget : WithLp.toLp 2 ![1 / 2, 0] = blockInsert x₀ 0 (1 / 2 : ℝ) := by
    ext j
    rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl <;> simp [x₀]
  have hstep : exactBlockStep benchmarkQuad2D benchmarkBox2D 0 x₀ = WithLp.toLp 2 ![1 / 2, 0] := by
    rw [htarget, exactBlockStep_eq_blockInsert_iff isClosed_benchmarkBox2D hx₀
      (by norm_num : (0 : ℝ) < 2) (strongConvexOn_slice_benchmarkQuad2D x₀ 0)
      continuous_benchmarkQuad2D.continuousOn]
    refine ⟨?_, isMinOn_iff.mpr fun v _ ↦ ?_⟩
    · rw [mem_blockSlice_iff, mem_benchmarkBox2D_iff]
      intro i
      rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
      · rw [blockInsert_same, mem_Icc]
        norm_num
      · have hne : (1 : Fin 2) ≠ 0 := by decide
        rw [blockInsert_ne hne]
        simp [x₀]
    · have hne : (1 : Fin 2) ≠ 0 := by decide
      simp only [benchmarkQuad2D_apply, blockInsert_same, blockInsert_ne hne]
      linarith [sq_nonneg (v - 1 / 2)]
  refine ⟨hstep, ?_⟩
  rw [hstep]
  have hx₀_val : benchmarkQuad2D x₀ = 1 / 2 := by
    simp only [benchmarkQuad2D_apply, x₀]
    norm_num
  have h1_val : benchmarkQuad2D (WithLp.toLp 2 ![1 / 2, 0]) = 1 / 4 := by
    simp only [benchmarkQuad2D_apply]
    norm_num
  linarith

end BenchmarkWitness

end PaperLib.Optimization
