module

public import PaperLib.Optimization.FirstOrder.StringAveraging

import PaperLib.Analysis.Convex.MaxAffineEnvelope
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
import Mathlib.Topology.Order.Compact

/-!
# Subgradient Superiorized DSAP and Strict Fejér Monotonicity

This module formalizes weak superiorization via subgradient-steered dynamic string-averaging
projections (Algorithm 1 + Algorithm 2) and Censor–Zaslavski's convergence and strict Fejér
monotonicity theorem on complete real inner product spaces:

1. **Subgradient Superiorized DSAP (`subgradSuperDir`, `IsSubgradSuperDSAPSeq`,
   `subgradSuperDSAPRun`)**: normalized negative subgradient perturbation directions (defaulting
   to `0` at unconstrained global minimizers where `0 ∈ hilbertSubdiff φ y`), nonemptiness of
   `hilbertSubdiff φ y` for continuous convex `φ`, constructive execution of Algorithm 1 on any
   Hilbert space, bounded-perturbation reduction, and vanishing of inner excursions.
2. **Convergence and strict Fejér monotonicity (`strict_fejer_monotone_superiorized_dsap`)**:
   under bounded regularity of nonempty closed convex constraints `C i`, convexity and continuity
   of `φ : H → ℝ`, and local `LBar`-Lipschitz continuity around a nonempty subset `CStar` of
   constrained minimizers `CMin`, every `IsSubgradSuperDSAPSeq` trajectory converges in norm to
   some `yStar ∈ ⋂ i, C i`, and satisfies the mutually exclusive dichotomy (`Xor`): either
   `yStar ∈ CMin`, or `yStar ∉ CMin` and there exist `k₀ : ℕ` and `c₀ ∈ (0, 1)` with quantitative
   and strict squared-distance Fejér decrease toward every `x ∈ CStar` for all `k ≥ k₀`, together
   with the `Finset.Ico 1 (NSeq k)` tail-sum corollary and `[FiniteDimensional ℝ H]`
   specializations (including automatic local Lipschitz bounds on compact subsets `CStar`).
3. **Concrete 2D Euclidean witnesses (`strictFejerConstraintFin2`,
   `strict_fejer_superiorized_dsap_fin2_witness`)**: on `EuclideanSpace ℝ (Fin 2)` with two
   orthogonal closed halfspaces intersecting in `[0, +∞) × {0}` and `φ(u₀, u₁) = u₀`, Algorithm 1
   realizes both alternatives of the strict Fejér dichotomy depending on the initial point, while
   strictly reducing the objective relative to the unperturbed DSAP limit.

## Main declarations

- **Subgradient directions & Algorithm 1**: `Optimization.subgradSuperDir` (`_def`,
  `_of_zero_mem`, `_of_zero_notMem`),
  `Optimization.norm_subgradSuperDir_le_one`, `Optimization.norm_subgradSuperDir_eq_one`,
  `Optimization.IsSubgradSuperDSAPSeq` (`_def`, `_iff`, `inner_sum_eq`, `norm_inner_sub_le`,
  `summable_norm_inner_end_sub`), `Optimization.subgradSuperInnerLoop`,
  `Optimization.subgradSuperDSAPRun` (`_zero`, `_succ`),
  `Optimization.isSubgradSuperDSAPSeq_subgradSuperDSAPRun`.
- **Strict Fejér monotonicity**: `Optimization.convex_constrainedMinSet`,
  `Optimization.isClosed_constrainedMinSet`,
  `Optimization.strict_fejer_monotone_superiorized_dsap`,
  `Optimization.strict_fejer_monotone_superiorized_dsap_xor`,
  `Optimization.strict_fejer_monotone_superiorized_dsap_ico_and_strict`,
  `Optimization.strict_fejer_monotone_superiorized_dsap_of_finiteDimensional`,
  `Optimization.strict_fejer_monotone_superiorized_dsap_of_compact_finiteDimensional`.
- **Witnesses**: `Optimization.strictFejerConstraintFin2`, `Optimization.strictFejerObjFin2`,
  `Optimization.strict_fejer_superiorized_dsap_fin2_witness`.
-/

@[expose] public section

open Filter Finset Set
open scoped BigOperators InnerProductSpace NNReal Topology

namespace Optimization

/-! ### Subgradient Superiorized DSAP (Algorithm 1 + Algorithm 2) -/

section ConstrainedMinSet

/-- Closedness of the constrained minimizer set `{x ∈ S | ∀ y ∈ S, φ x ≤ φ y}` for closed `S` and
continuous `φ`. -/
theorem isClosed_constrainedMinSet {X : Type*} [TopologicalSpace X] {S : Set X} {φ : X → ℝ}
    (hS : IsClosed S) (hφ : Continuous φ) : IsClosed {x ∈ S | ∀ y ∈ S, φ x ≤ φ y} := by
  have heq : {x ∈ S | ∀ y ∈ S, φ x ≤ φ y} = S ∩ ⋂ y ∈ S, {x : X | φ x ≤ φ y} := by ext x; simp
  rw [heq]
  exact hS.inter (isClosed_biInter fun _ _ ↦ isClosed_le hφ continuous_const)

/-- Convexity of the constrained minimizer set `{x ∈ S | ∀ y ∈ S, φ x ≤ φ y}` for convex `S` and
`ConvexOn ℝ S φ`. -/
theorem convex_constrainedMinSet {X : Type*} [AddCommMonoid X] [Module ℝ X] {S : Set X}
    {φ : X → ℝ} (hS : Convex ℝ S) (hφ : ConvexOn ℝ S φ) :
    Convex ℝ {x ∈ S | ∀ y ∈ S, φ x ≤ φ y} := by
  intro x₁ hx₁ x₂ hx₂ a b ha hb hab
  refine ⟨hS hx₁.1 hx₂.1 ha hb hab, fun y hy ↦ ?_⟩
  calc φ (a • x₁ + b • x₂)
      ≤ a * φ x₁ + b * φ x₂ := hφ.2 hx₁.1 hx₂.1 ha hb hab
    _ ≤ a * φ y + b * φ y :=
        add_le_add (mul_le_mul_of_nonneg_left (hx₁.2 y hy) ha)
          (mul_le_mul_of_nonneg_left (hx₂.2 y hy) hb)
    _ = φ y := by rw [← add_mul, hab, one_mul]
end ConstrainedMinSet

section SubgradSuperDSAP
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Normalized negative subgradient direction used in Algorithm 1: equals `0` when
`0 ∈ hilbertSubdiff φ y`, and `-(‖s‖⁻¹ • s)` otherwise. -/
noncomputable def subgradSuperDir (φ : H → ℝ) (y s : H) : H :=
  @ite H ((0 : H) ∈ hilbertSubdiff φ y) (Classical.propDecidable _) 0 (-(‖s‖⁻¹ • s))

/-- Definitional unfolding of `Optimization.subgradSuperDir`. -/
theorem subgradSuperDir_def (φ : H → ℝ) (y s : H) :
    subgradSuperDir φ y s =
      @ite H ((0 : H) ∈ hilbertSubdiff φ y) (Classical.propDecidable _) 0 (-(‖s‖⁻¹ • s)) := rfl

@[simp] theorem subgradSuperDir_of_zero_mem {φ : H → ℝ} {y : H}
    (h0 : (0 : H) ∈ hilbertSubdiff φ y) (s : H) : subgradSuperDir φ y s = 0 := by
  rw [subgradSuperDir_def, ite_eq_left h0]

theorem subgradSuperDir_of_zero_notMem {φ : H → ℝ} {y : H}
    (h0 : (0 : H) ∉ hilbertSubdiff φ y) (s : H) : subgradSuperDir φ y s = -(‖s‖⁻¹ • s) := by
  rw [subgradSuperDir_def, ite_eq_right h0]

/-- Every direction produced by `subgradSuperDir` has norm at most `1`. -/
theorem norm_subgradSuperDir_le_one (φ : H → ℝ) (y s : H) :
    ‖subgradSuperDir φ y s‖ ≤ 1 := by
  by_cases h0 : (0 : H) ∈ hilbertSubdiff φ y
  · simp [h0]
  · rw [subgradSuperDir_of_zero_notMem h0, norm_neg, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg s))]
    by_cases hs : ‖s‖ = 0 <;> simp [hs]

/-- When `0 ∉ hilbertSubdiff φ y` and `s ∈ hilbertSubdiff φ y`, `s ≠ 0` and
`subgradSuperDir φ y s` has unit norm `1`. -/
theorem norm_subgradSuperDir_eq_one {φ : H → ℝ} {y s : H}
    (h0 : (0 : H) ∉ hilbertSubdiff φ y) (hs : s ∈ hilbertSubdiff φ y) :
    ‖subgradSuperDir φ y s‖ = 1 := by
  have hs_ne : s ≠ 0 := fun heq ↦ h0 (heq ▸ hs)
  rw [subgradSuperDir_of_zero_notMem h0, norm_neg, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg s)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hs_ne)]

/-- Relational specification of a sequence `y : ℕ → H` generated by Subgradient Superiorized DSAP
(Algorithm 1 interlaced with DSAP operators `stringAvgProj C (Ω k) (w k)`): at outer iteration `k`,
`1 ≤ NSeq k ≤ N` inner steps take normalized negative subgradient steps of sizes `β k n ∈ (0, 1]`
with summable total step-size series `∑_k ∑_{n < NSeq k} β k n < ∞`, followed by `stringAvgProj`. -/
def IsSubgradSuperDSAPSeq {ι : Type*} (C : ι → Set H) (φ : H → ℝ)
    (Ω : ℕ → Finset (List ι)) (w : ℕ → List ι → ℝ)
    (N : ℕ) (NSeq : ℕ → ℕ) (β : ℕ → ℕ → ℝ)
    (yInner s v : ℕ → ℕ → H) (y : ℕ → H) : Prop :=
  (∀ k, 1 ≤ NSeq k ∧ NSeq k ≤ N) ∧
    (∀ k n, n < NSeq k → 0 < β k n ∧ β k n ≤ 1) ∧
    Summable (fun k ↦ ∑ n ∈ Finset.range (NSeq k), β k n) ∧
    (∀ k, yInner k 0 = y k) ∧
    (∀ k n, n < NSeq k →
      s k n ∈ hilbertSubdiff φ (yInner k n) ∧
      v k n = @ite H ((0 : H) ∈ hilbertSubdiff φ (yInner k n))
        (Classical.propDecidable _) 0 (-(‖s k n‖⁻¹ • s k n)) ∧
      yInner k (n + 1) = yInner k n + β k n • v k n) ∧
    (∀ k, y (k + 1) = stringAvgProj C (Ω k) (w k) (yInner k (NSeq k)))

/-- Definitional unfolding of `Optimization.IsSubgradSuperDSAPSeq`. -/
theorem isSubgradSuperDSAPSeq_def {ι : Type*} (C : ι → Set H) (φ : H → ℝ)
    (Ω : ℕ → Finset (List ι)) (w : ℕ → List ι → ℝ)
    (N : ℕ) (NSeq : ℕ → ℕ) (β : ℕ → ℕ → ℝ)
    (yInner s v : ℕ → ℕ → H) (y : ℕ → H) :
    IsSubgradSuperDSAPSeq C φ Ω w N NSeq β yInner s v y =
      ((∀ k, 1 ≤ NSeq k ∧ NSeq k ≤ N) ∧
        (∀ k n, n < NSeq k → 0 < β k n ∧ β k n ≤ 1) ∧
        Summable (fun k ↦ ∑ n ∈ Finset.range (NSeq k), β k n) ∧
        (∀ k, yInner k 0 = y k) ∧
        (∀ k n, n < NSeq k →
          s k n ∈ hilbertSubdiff φ (yInner k n) ∧
          v k n = @ite H ((0 : H) ∈ hilbertSubdiff φ (yInner k n))
            (Classical.propDecidable _) 0 (-(‖s k n‖⁻¹ • s k n)) ∧
          yInner k (n + 1) = yInner k n + β k n • v k n) ∧
        (∀ k, y (k + 1) = stringAvgProj C (Ω k) (w k) (yInner k (NSeq k)))) := rfl

@[simp, grind =]
theorem isSubgradSuperDSAPSeq_iff {ι : Type*} {C : ι → Set H} {φ : H → ℝ}
    {Ω : ℕ → Finset (List ι)} {w : ℕ → List ι → ℝ}
    {N : ℕ} {NSeq : ℕ → ℕ} {β : ℕ → ℕ → ℝ}
    {yInner s v : ℕ → ℕ → H} {y : ℕ → H} :
    IsSubgradSuperDSAPSeq C φ Ω w N NSeq β yInner s v y ↔
      (∀ k, 1 ≤ NSeq k ∧ NSeq k ≤ N) ∧
        (∀ k n, n < NSeq k → 0 < β k n ∧ β k n ≤ 1) ∧
        Summable (fun k ↦ ∑ n ∈ Finset.range (NSeq k), β k n) ∧
        (∀ k, yInner k 0 = y k) ∧
        (∀ k n, n < NSeq k →
          s k n ∈ hilbertSubdiff φ (yInner k n) ∧
          v k n = @ite H ((0 : H) ∈ hilbertSubdiff φ (yInner k n))
            (Classical.propDecidable _) 0 (-(‖s k n‖⁻¹ • s k n)) ∧
          yInner k (n + 1) = yInner k n + β k n • v k n) ∧
        (∀ k, y (k + 1) = stringAvgProj C (Ω k) (w k) (yInner k (NSeq k))) := Iff.rfl

/-- Telescoping representation of the `n`-th inner iterate:
`yInner k n = y k + ∑ j ∈ Finset.range n, β k j • v k j` for all `n ≤ NSeq k`. -/
theorem IsSubgradSuperDSAPSeq.inner_sum_eq {ι : Type*} {C : ι → Set H} {φ : H → ℝ}
    {Ω : ℕ → Finset (List ι)} {w : ℕ → List ι → ℝ}
    {N : ℕ} {NSeq : ℕ → ℕ} {β : ℕ → ℕ → ℝ}
    {yInner s v : ℕ → ℕ → H} {y : ℕ → H}
    (halg : IsSubgradSuperDSAPSeq C φ Ω w N NSeq β yInner s v y) (k : ℕ) :
    ∀ n ≤ NSeq k, yInner k n = y k + ∑ j ∈ Finset.range n, β k j • v k j
  | 0, _ => by simp [halg.2.2.2.1 k]
  | n + 1, hn => by
    have hstep := (halg.2.2.2.2.1 k n (Nat.lt_of_succ_le hn)).2.2
    rw [hstep, halg.inner_sum_eq k n (Nat.le_of_succ_le hn), Finset.sum_range_succ, add_assoc]

/-- Norm excursion bound along the inner loop: for every `n ≤ NSeq k`,
`‖yInner k n - y k‖ ≤ ∑ j ∈ Finset.range (NSeq k), β k j`. -/
theorem IsSubgradSuperDSAPSeq.norm_inner_sub_le {ι : Type*} {C : ι → Set H} {φ : H → ℝ}
    {Ω : ℕ → Finset (List ι)} {w : ℕ → List ι → ℝ}
    {N : ℕ} {NSeq : ℕ → ℕ} {β : ℕ → ℕ → ℝ}
    {yInner s v : ℕ → ℕ → H} {y : ℕ → H}
    (halg : IsSubgradSuperDSAPSeq C φ Ω w N NSeq β yInner s v y) {k n : ℕ} (hn : n ≤ NSeq k) :
    ‖yInner k n - y k‖ ≤ ∑ j ∈ Finset.range (NSeq k), β k j := by
  rw [halg.inner_sum_eq k n hn, add_sub_cancel_left]
  calc ‖∑ j ∈ Finset.range n, β k j • v k j‖
      ≤ ∑ j ∈ Finset.range n, ‖β k j • v k j‖ := norm_sum_le _ _
    _ ≤ ∑ j ∈ Finset.range n, β k j := Finset.sum_le_sum fun j hj ↦ by
        have hj_lt : j < NSeq k := (Finset.mem_range.mp hj).trans_le hn
        have hβ_pos := (halg.2.1 k j hj_lt).1
        have hv_norm : ‖v k j‖ ≤ 1 := by
          rw [(halg.2.2.2.2.1 k j hj_lt).2.1, ← subgradSuperDir_def]
          exact norm_subgradSuperDir_le_one φ (yInner k j) (s k j)
        rw [norm_smul, Real.norm_of_nonneg hβ_pos.le]
        exact (mul_le_mul_of_nonneg_left hv_norm hβ_pos.le).trans_eq (mul_one _)
    _ ≤ ∑ j ∈ Finset.range (NSeq k), β k j :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hn) fun j hj _ ↦
          (halg.2.1 k j (Finset.mem_range.mp hj)).1.le

/-- Summability of the total inner perturbation norms `k ↦ ‖yInner k (NSeq k) - y k‖`. -/
theorem IsSubgradSuperDSAPSeq.summable_norm_inner_end_sub {ι : Type*} {C : ι → Set H} {φ : H → ℝ}
    {Ω : ℕ → Finset (List ι)} {w : ℕ → List ι → ℝ}
    {N : ℕ} {NSeq : ℕ → ℕ} {β : ℕ → ℕ → ℝ}
    {yInner s v : ℕ → ℕ → H} {y : ℕ → H}
    (halg : IsSubgradSuperDSAPSeq C φ Ω w N NSeq β yInner s v y) :
    Summable (fun k ↦ ‖yInner k (NSeq k) - y k‖) :=
  Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun _ ↦ halg.norm_inner_sub_le le_rfl) halg.2.2.1

/-- Canonical subgradient selection from `hilbertSubdiff φ y`, defaulting to `0` if empty. -/
noncomputable def subgradChoice (φ : H → ℝ) (y : H) : H :=
  @dite H (hilbertSubdiff φ y).Nonempty (Classical.propDecidable _)
    (fun h ↦ Classical.choose h) (fun _ ↦ 0)

private lemma subgradChoice_mem [CompleteSpace H] {φ : H → ℝ} (hφ : ConvexOn ℝ Set.univ φ)
    (hcont : Continuous φ) (y : H) :
    subgradChoice φ y ∈ hilbertSubdiff φ y := by
  have hne := nonempty_hilbertSubdiff hφ hcont.continuousAt (x₀ := y)
  rw [subgradChoice, dite_eq_left hne]
  exact Classical.choose_spec hne

/-- Inner subgradient perturbation loop of Algorithm 1 starting at `y₀` with step sizes `βk`. -/
noncomputable def subgradSuperInnerLoop (φ : H → ℝ) (βk : ℕ → ℝ) (y₀ : H) : ℕ → H
  | 0 => y₀
  | n + 1 =>
    let yn := subgradSuperInnerLoop φ βk y₀ n
    yn + βk n • subgradSuperDir φ yn (subgradChoice φ yn)

/-- Constructive Algorithm 1 runner starting from `y₀`, choosing a canonical subgradient in
`hilbertSubdiff φ` at each inner step and applying `stringAvgProj C (Ω k) (w k)` at each outer
step. -/
noncomputable def subgradSuperDSAPRun {ι : Type*} (C : ι → Set H) (φ : H → ℝ)
    (Ω : ℕ → Finset (List ι)) (w : ℕ → List ι → ℝ)
    (NSeq : ℕ → ℕ) (β : ℕ → ℕ → ℝ) (y₀ : H) : ℕ → H
  | 0 => y₀
  | k + 1 =>
    stringAvgProj C (Ω k) (w k)
      (subgradSuperInnerLoop φ (β k) (subgradSuperDSAPRun C φ Ω w NSeq β y₀ k) (NSeq k))

@[simp] theorem subgradSuperDSAPRun_zero {ι : Type*} (C : ι → Set H) (φ : H → ℝ)
    (Ω : ℕ → Finset (List ι)) (w : ℕ → List ι → ℝ)
    (NSeq : ℕ → ℕ) (β : ℕ → ℕ → ℝ) (y₀ : H) :
    subgradSuperDSAPRun C φ Ω w NSeq β y₀ 0 = y₀ := rfl

@[simp] theorem subgradSuperDSAPRun_succ {ι : Type*} (C : ι → Set H) (φ : H → ℝ)
    (Ω : ℕ → Finset (List ι)) (w : ℕ → List ι → ℝ)
    (NSeq : ℕ → ℕ) (β : ℕ → ℕ → ℝ) (y₀ : H) (k : ℕ) :
    subgradSuperDSAPRun C φ Ω w NSeq β y₀ (k + 1) =
      stringAvgProj C (Ω k) (w k)
        (subgradSuperInnerLoop φ (β k) (subgradSuperDSAPRun C φ Ω w NSeq β y₀ k) (NSeq k)) := rfl

section CompleteHilbert
variable [CompleteSpace H]

/-- For any continuous convex `φ : H → ℝ`, admissible step counts `1 ≤ NSeq k ≤ N`, and summable
step sizes `β k n ∈ (0, 1]`, the constructive runner `subgradSuperDSAPRun` satisfies
`IsSubgradSuperDSAPSeq` from every starting point `y₀ : H`. -/
theorem isSubgradSuperDSAPSeq_subgradSuperDSAPRun {ι : Type*} (C : ι → Set H) {φ : H → ℝ}
    (hφ_conv : ConvexOn ℝ Set.univ φ) (hφ_cont : Continuous φ)
    (Ω : ℕ → Finset (List ι)) (w : ℕ → List ι → ℝ)
    {N : ℕ} {NSeq : ℕ → ℕ} (hNSeq : ∀ k, 1 ≤ NSeq k ∧ NSeq k ≤ N)
    {β : ℕ → ℕ → ℝ} (hβ_bounds : ∀ k n, n < NSeq k → 0 < β k n ∧ β k n ≤ 1)
    (hβ_sum : Summable (fun k ↦ ∑ n ∈ Finset.range (NSeq k), β k n)) (y₀ : H) :
    ∃ yInner s v : ℕ → ℕ → H,
      IsSubgradSuperDSAPSeq C φ Ω w N NSeq β yInner s v
        (subgradSuperDSAPRun C φ Ω w NSeq β y₀) := by
  let y := subgradSuperDSAPRun C φ Ω w NSeq β y₀
  let yInner : ℕ → ℕ → H := fun k n ↦ subgradSuperInnerLoop φ (β k) (y k) n
  let s : ℕ → ℕ → H := fun k n ↦ subgradChoice φ (yInner k n)
  let v : ℕ → ℕ → H := fun k n ↦ subgradSuperDir φ (yInner k n) (s k n)
  exact ⟨yInner, s, v, hNSeq, hβ_bounds, hβ_sum, fun _ ↦ rfl,
    fun k n _ ↦ ⟨subgradChoice_mem hφ_conv hφ_cont (yInner k n), rfl, rfl⟩,
    fun k ↦ subgradSuperDSAPRun_succ C φ Ω w NSeq β y₀ k⟩

/-! ### Censor–Zaslavski convergence and strict Fejér monotonicity -/

omit [CompleteSpace H] in
private lemma inner_subgrad_step_sq_le {φ : H → ℝ} {y_kn s_kn v_kn x : H}
    {β_kn ρ LBar δ φStar : ℝ}
    (hs : s_kn ∈ hilbertSubdiff φ y_kn)
    (hv : v_kn = @ite H ((0 : H) ∈ hilbertSubdiff φ y_kn)
      (Classical.propDecidable _) 0 (-(‖s_kn‖⁻¹ • s_kn)))
    (hx_φ : φ x = φStar) (hρ_pos : 0 < ρ) (hLρ : LBar * ρ ≤ δ / 2)
    (hlip : ∀ z : H, ‖x - z‖ ≤ ρ → |φ x - φ z| ≤ LBar * ‖x - z‖)
    (hφ_low : φStar + δ / 2 ≤ φ y_kn) (hδ_pos : 0 < δ)
    (hβ_pos : 0 < β_kn) (hβ_le : β_kn ≤ ρ) :
    ‖(y_kn + β_kn • v_kn) - x‖ ^ 2 ≤ ‖y_kn - x‖ ^ 2 - (ρ / 2) * β_kn := by
  have h0_notMem : (0 : H) ∉ hilbertSubdiff φ y_kn := fun h0 ↦ by
    have hmin := (zero_mem_hilbertSubdiff_iff.mp h0) x
    linarith
  have hs_ne : s_kn ≠ 0 := fun heq ↦ h0_notMem (heq ▸ hs)
  have hs_norm_pos : 0 < ‖s_kn‖ := norm_pos_iff.mpr hs_ne
  set u : H := ‖s_kn‖⁻¹ • s_kn
  have hu_norm : ‖u‖ = 1 := by
    dsimp [u]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs_norm_pos.le),
      inv_mul_cancel₀ hs_norm_pos.ne']
  have hv_eq : v_kn = -u := by rw [hv, ite_eq_right h0_notMem]
  set z : H := x + ρ • u
  have hxz_norm : ‖x - z‖ = ρ := by
    rw [show x - z = -(ρ • u) by dsimp [z]; abel, norm_neg, norm_smul,
      Real.norm_of_nonneg hρ_pos.le, hu_norm, mul_one]
  have hφ_z : φ z ≤ φ y_kn := by
    have hlip_z := hlip z hxz_norm.le
    rw [hxz_norm, hx_φ] at hlip_z
    linarith [(abs_le.mp hlip_z).1]
  have hsub := (mem_hilbertSubdiff_iff.mp hs) z
  have hinner_s : ⟪s_kn, x - y_kn⟫_ℝ + ρ * ‖s_kn‖ ≤ 0 := by
    have hz_split : z - y_kn = (x - y_kn) + ρ • u := by dsimp [z]; abel
    have hsu : ⟪s_kn, ρ • u⟫_ℝ = ρ * ‖s_kn‖ := by
      dsimp [u]
      rw [real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq, sq,
        inv_mul_cancel_left₀ hs_norm_pos.ne']
    rw [hz_split, inner_add_right, hsu] at hsub
    linarith
  have hinner_v : ⟪v_kn, y_kn - x⟫_ℝ ≤ -ρ := by
    have h1 : ⟪v_kn, y_kn - x⟫_ℝ * ‖s_kn‖ = ⟪s_kn, x - y_kn⟫_ℝ := by
      rw [hv_eq, inner_neg_left]
      dsimp [u]
      rw [real_inner_smul_left, show y_kn - x = -(x - y_kn) by abel, inner_neg_right]
      field_simp [hs_norm_pos.ne']
    exact le_of_mul_le_mul_right (by linarith : ⟪v_kn, y_kn - x⟫_ℝ * ‖s_kn‖ ≤ (-ρ) * ‖s_kn‖)
      hs_norm_pos
  have hv_norm : ‖v_kn‖ = 1 := by rw [hv_eq, norm_neg, hu_norm]
  have hexp : ‖(y_kn + β_kn • v_kn) - x‖ ^ 2 =
      ‖y_kn - x‖ ^ 2 + 2 * β_kn * ⟪v_kn, y_kn - x⟫_ℝ + β_kn ^ 2 := by
    rw [show (y_kn + β_kn • v_kn) - x = (y_kn - x) + β_kn • v_kn by abel, norm_add_sq_real,
      real_inner_smul_right, real_inner_comm (y_kn - x) v_kn, norm_smul,
      Real.norm_of_nonneg hβ_pos.le, hv_norm, mul_one]
    ring
  nlinarith

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
private lemma inner_loop_fejer_telescope {yInner : ℕ → H} {βk : ℕ → ℝ} {x : H} {c₀ : ℝ}
    {M : ℕ} (hstep : ∀ n < M, ‖yInner (n + 1) - x‖ ^ 2 ≤ ‖yInner n - x‖ ^ 2 - c₀ * βk n) :
    ‖yInner M - x‖ ^ 2 ≤ ‖yInner 0 - x‖ ^ 2 - c₀ * ∑ n ∈ Finset.range M, βk n := by
  induction M with
  | zero => simp
  | succ M ih =>
    have hprev := ih fun n hn ↦ hstep n (Nat.lt_succ_of_lt hn)
    have hlast := hstep M (Nat.lt_succ_self M)
    rw [Finset.sum_range_succ, mul_add]
    linarith

/-- **Censor–Zaslavski convergence and strict Fejér monotonicity of superiorized DSAP**:
under bounded regularity of nonempty closed convex sets `C : ι → Set H` with nonempty
intersection `C_inter := ⋂ i, C i`, global convexity and continuity of `φ : H → ℝ`, a nonempty
subset `CStar ⊆ CMin := {x ∈ C_inter | ∀ z ∈ C_inter, φ x ≤ φ z}` on which `φ` is locally
`LBar`-Lipschitz within radius `r₀ ∈ (0, 1]` (`1 ≤ LBar`), `0 < Δ`, `0 < qBar`, and dynamic
weights `(Ω k, w k)` in `IsBoundedStringWeights Δ qBar`, every Algorithm 1 sequence `y` converges
strongly to some `yStar ∈ ⋂ i, C i`, and either `yStar ∈ CMin` or `yStar ∉ CMin` with uniform
quantitative squared-distance decrease toward all `x ∈ CStar` for all `k ≥ k₀`. -/
theorem strict_fejer_monotone_superiorized_dsap {ι : Type*} [Finite ι]
    {C : ι → Set H}
    (hne : ∀ i, (C i).Nonempty) (hclosed : ∀ i, IsClosed (C i)) (hconv : ∀ i, Convex ℝ (C i))
    (hreg : IsBoundedlyRegularFamily C)
    {φ : H → ℝ} (hφ_conv : ConvexOn ℝ Set.univ φ) (hφ_cont : Continuous φ)
    {CStar : Set H}
    (hCStar_sub : CStar ⊆ {x ∈ ⋂ i, C i | ∀ z ∈ ⋂ i, C i, φ x ≤ φ z})
    (hCStar_ne : CStar.Nonempty)
    {r₀ LBar : ℝ} (hr₀ : r₀ ∈ Set.Ioc (0 : ℝ) 1) (hLBar : 1 ≤ LBar)
    (hlip : ∀ x ∈ CStar, ∀ y : H, ‖x - y‖ ≤ r₀ → |φ x - φ y| ≤ LBar * ‖x - y‖)
    {Δ : ℝ} (hΔ : 0 < Δ) {qBar : ℕ} (_hqBar : 0 < qBar)
    {Ω : ℕ → Finset (List ι)} {w : ℕ → List ι → ℝ}
    (hw : ∀ k, IsBoundedStringWeights Δ qBar (Ω k) (w k))
    {N : ℕ} {NSeq : ℕ → ℕ} {β : ℕ → ℕ → ℝ}
    {yInner s v : ℕ → ℕ → H} {y : ℕ → H}
    (halg : IsSubgradSuperDSAPSeq C φ Ω w N NSeq β yInner s v y) :
    ∃ yStar ∈ ⋂ i, C i, Tendsto y atTop (𝓝 yStar) ∧
      ((yStar ∈ {x ∈ ⋂ i, C i | ∀ z ∈ ⋂ i, C i, φ x ≤ φ z}) ∨
        (yStar ∉ {x ∈ ⋂ i, C i | ∀ z ∈ ⋂ i, C i, φ x ≤ φ z} ∧
          ∃ k₀ : ℕ, ∃ c₀ : ℝ, 0 < c₀ ∧ c₀ < 1 ∧
            ∀ x ∈ CStar, ∀ k ≥ k₀,
              ‖y (k + 1) - x‖ ^ 2 ≤
                ‖y k - x‖ ^ 2 - c₀ * ∑ n ∈ Finset.range (NSeq k), β k n)) := by
  set C_inter : Set H := ⋂ i, C i
  set CMin : Set H := {x ∈ C_inter | ∀ z ∈ C_inter, φ x ≤ φ z}
  obtain ⟨x₀, hx₀_star⟩ := hCStar_ne
  have hx₀_min : x₀ ∈ CMin := hCStar_sub hx₀_star
  have hinter_ne : C_inter.Nonempty := ⟨x₀, hx₀_min.1⟩
  let p : ℕ → H := fun k ↦ yInner k (NSeq k) - y k
  have hstep_p : ∀ k, y (k + 1) = stringAvgProj C (Ω k) (w k) (y k + p k) := fun k ↦ by
    dsimp [p]; rw [add_sub_cancel]; exact halg.2.2.2.2.2 k
  obtain ⟨yStar, hyStar_mem, hy_lim⟩ :=
    dsap_additive_perturbed_tendsto hne hclosed hconv hinter_ne hreg hΔ hw
      halg.summable_norm_inner_end_sub hstep_p
  refine ⟨yStar, hyStar_mem, hy_lim, ?_⟩
  by_cases hyStar_min : yStar ∈ CMin
  · exact Or.inl hyStar_min
  · right
    refine ⟨hyStar_min, ?_⟩
    set φStar : ℝ := φ x₀
    have hx_φ : ∀ x ∈ CStar, φ x = φStar := fun x hx ↦
      le_antisymm ((hCStar_sub hx).2 x₀ hx₀_min.1) (hx₀_min.2 x (hCStar_sub hx).1)
    -- Use convexity of `φ` on the midpoint `(1/2) • yStar + (1/2) • x₀ ∈ C_inter` to witness
    -- `0 < φ yStar - φStar`: if `φ yStar ≤ φStar`, midpoint convexity forces `yStar ∈ CMin`!
    have hδ_pos : 0 < φ yStar - φStar := by
      by_contra hle; push Not at hle
      have hmid_mem : (1 / 2 : ℝ) • yStar + (1 / 2 : ℝ) • x₀ ∈ C_inter :=
        (convex_iInter hconv) hyStar_mem hx₀_min.1 (by norm_num) (by norm_num) (by norm_num)
      have hmid_ge : φStar ≤ φ ((1 / 2 : ℝ) • yStar + (1 / 2 : ℝ) • x₀) := hx₀_min.2 _ hmid_mem
      have hmid_le : φ ((1 / 2 : ℝ) • yStar + (1 / 2 : ℝ) • x₀) ≤
          (1 / 2 : ℝ) * φ yStar + (1 / 2 : ℝ) * φStar :=
        hφ_conv.2 (mem_univ yStar) (mem_univ x₀) (by norm_num) (by norm_num) (by norm_num)
      have heq_φ : φ yStar = φStar := by linarith
      exact hyStar_min ⟨hyStar_mem, fun z hz ↦ heq_φ ▸ hx₀_min.2 z hz⟩
    set δ : ℝ := φ yStar - φStar
    have hLBar_pos : 0 < LBar := zero_lt_one.trans_le hLBar
    set ρ : ℝ := min r₀ (δ / (2 * LBar))
    have hρ_pos : 0 < ρ := lt_min hr₀.1 (div_pos hδ_pos (by positivity))
    have hρ_le_r₀ : ρ ≤ r₀ := min_le_left _ _
    have hρ_le_one : ρ ≤ 1 := hρ_le_r₀.trans hr₀.2
    have hLρ : LBar * ρ ≤ δ / 2 := by
      calc LBar * ρ ≤ LBar * (δ / (2 * LBar)) :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) hLBar_pos.le
        _ = δ / 2 := by field_simp [hLBar_pos.ne']
    set c₀ : ℝ := ρ / 2
    have hc₀_pos : 0 < c₀ := half_pos hρ_pos
    have hc₀_lt_one : c₀ < 1 := by dsimp [c₀]; linarith
    obtain ⟨η, hη_pos, hφ_ball⟩ :=
      Metric.continuousAt_iff.mp hφ_cont.continuousAt (δ / 2) (half_pos hδ_pos)
    have hβ_sum_zero : Tendsto (fun k ↦ ∑ n ∈ Finset.range (NSeq k), β k n) atTop (𝓝 0) :=
      halg.2.2.1.tendsto_atTop_zero
    have hy_ev : ∀ᶠ k in atTop, ‖y k - yStar‖ < η / 2 :=
      (tendsto_iff_norm_sub_tendsto_zero.mp hy_lim |> tendsto_order.mp).2 (η / 2) (half_pos hη_pos)
    have hβ_ev : ∀ᶠ k in atTop,
        (∑ n ∈ Finset.range (NSeq k), β k n) < min (η / 2) ρ :=
      (tendsto_order.mp hβ_sum_zero).2 (min (η / 2) ρ) (lt_min (half_pos hη_pos) hρ_pos)
    obtain ⟨k₀, hk₀⟩ := eventually_atTop.mp (hy_ev.and hβ_ev)
    refine ⟨k₀, c₀, hc₀_pos, hc₀_lt_one, fun x hx_star k hk ↦ ?_⟩
    obtain ⟨hyk_dist, hβk_lt⟩ := hk₀ k hk
    have hinner_step : ∀ n < NSeq k,
        ‖yInner k (n + 1) - x‖ ^ 2 ≤ ‖yInner k n - x‖ ^ 2 - c₀ * β k n := fun n hn ↦ by
      have hexcur : ‖yInner k n - y k‖ ≤ ∑ j ∈ Finset.range (NSeq k), β k j :=
        halg.norm_inner_sub_le hn.le
      have hdist_yStar : dist (yInner k n) yStar < η := by
        rw [dist_eq_norm, show yInner k n - yStar = (yInner k n - y k) + (y k - yStar) by abel]
        have hlt_η2 : ∑ j ∈ Finset.range (NSeq k), β k j < η / 2 :=
          hβk_lt.trans_le (min_le_left _ _)
        linarith [norm_add_le (yInner k n - y k) (y k - yStar)]
      have hφ_close := hφ_ball hdist_yStar
      rw [Real.dist_eq] at hφ_close
      have hφ_low : φStar + δ / 2 ≤ φ (yInner k n) := by
        have habs := (abs_lt.mp hφ_close).1; dsimp [δ] at habs ⊢; linarith
      have hβ_pos := (halg.2.1 k n hn).1
      have hβ_le_sum : β k n ≤ ∑ j ∈ Finset.range (NSeq k), β k j :=
        Finset.single_le_sum (fun j hj ↦ (halg.2.1 k j (Finset.mem_range.mp hj)).1.le)
          (Finset.mem_range.mpr hn)
      have hβ_le_ρ : β k n ≤ ρ := hβ_le_sum.trans (hβk_lt.le.trans (min_le_right _ _))
      obtain ⟨hs_kn, hv_kn, hy_succ⟩ := halg.2.2.2.2.1 k n hn
      rw [hy_succ]
      exact inner_subgrad_step_sq_le hs_kn hv_kn (hx_φ x hx_star) hρ_pos hLρ
        (fun z hz ↦ hlip x hx_star z (hz.trans hρ_le_r₀)) hφ_low hδ_pos hβ_pos hβ_le_ρ
    have htele := inner_loop_fejer_telescope hinner_step
    rw [halg.2.2.2.1 k] at htele
    have hw_adm : IsAdmissibleStringWeights (Ω k) (w k) := (hw k).isAdmissibleStringWeights
    have hx_inter : x ∈ C_inter := (hCStar_sub hx_star).1
    have hdsap_nonexp : ‖y (k + 1) - x‖ ≤ ‖yInner k (NSeq k) - x‖ :=
      calc ‖y (k + 1) - x‖
          = ‖stringAvgProj C (Ω k) (w k) (yInner k (NSeq k)) -
              stringAvgProj C (Ω k) (w k) x‖ := by
            rw [halg.2.2.2.2.2 k, hw_adm.stringAvgProj_eq_self_of_mem_iInter hx_inter]
        _ ≤ ‖yInner k (NSeq k) - x‖ :=
            hw_adm.norm_stringAvgProj_sub_le hne hclosed hconv (yInner k (NSeq k)) x
    have hdsap_sq : ‖y (k + 1) - x‖ ^ 2 ≤ ‖yInner k (NSeq k) - x‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hdsap_nonexp 2
    linarith

/-- Exclusive-or (`Xor`) formulation of Censor–Zaslavski's strict Fejér monotonicity theorem,
making explicit that alternatives `(a)` (`yStar ∈ CMin`) and `(b)` (`yStar ∉ CMin` with strict
Fejér monotonicity) are mutually exclusive, without assuming `qBar > 0` explicitly (since fit
nonempty constraint sets force `qBar ≥ 1` whenever `0 < m`, and `m = 0` is immediate). -/
theorem strict_fejer_monotone_superiorized_dsap_xor {ι : Type*} [Finite ι]
    {C : ι → Set H}
    (hne : ∀ i, (C i).Nonempty) (hclosed : ∀ i, IsClosed (C i)) (hconv : ∀ i, Convex ℝ (C i))
    (hreg : IsBoundedlyRegularFamily C)
    {φ : H → ℝ} (hφ_conv : ConvexOn ℝ Set.univ φ) (hφ_cont : Continuous φ)
    {CStar : Set H}
    (hCStar_sub : CStar ⊆ {x ∈ ⋂ i, C i | ∀ z ∈ ⋂ i, C i, φ x ≤ φ z})
    (hCStar_ne : CStar.Nonempty)
    {r₀ LBar : ℝ} (hr₀ : r₀ ∈ Set.Ioc (0 : ℝ) 1) (hLBar : 1 ≤ LBar)
    (hlip : ∀ x ∈ CStar, ∀ y : H, ‖x - y‖ ≤ r₀ → |φ x - φ y| ≤ LBar * ‖x - y‖)
    {Δ : ℝ} (hΔ : 0 < Δ) {qBar : ℕ}
    {Ω : ℕ → Finset (List ι)} {w : ℕ → List ι → ℝ}
    (hw : ∀ k, IsBoundedStringWeights Δ qBar (Ω k) (w k))
    {N : ℕ} {NSeq : ℕ → ℕ} {β : ℕ → ℕ → ℝ}
    {yInner s v : ℕ → ℕ → H} {y : ℕ → H}
    (halg : IsSubgradSuperDSAPSeq C φ Ω w N NSeq β yInner s v y) :
    ∃ yStar ∈ ⋂ i, C i, Tendsto y atTop (𝓝 yStar) ∧
      Xor (yStar ∈ {x ∈ ⋂ i, C i | ∀ z ∈ ⋂ i, C i, φ x ≤ φ z})
        (yStar ∉ {x ∈ ⋂ i, C i | ∀ z ∈ ⋂ i, C i, φ x ≤ φ z} ∧
          ∃ k₀ : ℕ, ∃ c₀ : ℝ, 0 < c₀ ∧ c₀ < 1 ∧
            ∀ x ∈ CStar, ∀ k ≥ k₀,
              ‖y (k + 1) - x‖ ^ 2 ≤
                ‖y k - x‖ ^ 2 - c₀ * ∑ n ∈ Finset.range (NSeq k), β k n) := by
  have : Nonempty ι := (hw 0).isAdmissibleStringWeights.nonempty_index
  have hqBar_pos : 0 < qBar := (hw 0).one_le_qBar
  obtain ⟨yStar, hyStar_mem, hy_lim, hdich⟩ :=
    strict_fejer_monotone_superiorized_dsap hne hclosed hconv hreg hφ_conv hφ_cont
      hCStar_sub hCStar_ne hr₀ hLBar hlip hΔ hqBar_pos hw halg
  refine ⟨yStar, hyStar_mem, hy_lim, ?_⟩
  rcases hdich with h1 | h2
  · exact Or.inl ⟨h1, fun h ↦ h.1 h1⟩
  · exact Or.inr ⟨h2, h2.1⟩

/-- **Strict inequality and `Ico 1` tail-sum corollary** of Censor–Zaslavski's theorem: when
`yStar ∉ CMin`, for every `x ∈ CStar` and `k ≥ k₀`, both the `Finset.Ico 1 (NSeq k)` decrease
bound (matching Censor–Zaslavski's `∑_{n=1}^{N_k-1} β_{k,n}` inequality) AND the strict norm-square
contraction `‖y (k + 1) - x‖ ^ 2 < ‖y k - x‖ ^ 2` hold simultaneously (using `1 ≤ NSeq k` and
`0 < β k 0`). -/
theorem strict_fejer_monotone_superiorized_dsap_ico_and_strict {ι : Type*} [Finite ι]
    {C : ι → Set H}
    (hne : ∀ i, (C i).Nonempty) (hclosed : ∀ i, IsClosed (C i)) (hconv : ∀ i, Convex ℝ (C i))
    (hreg : IsBoundedlyRegularFamily C)
    {φ : H → ℝ} (hφ_conv : ConvexOn ℝ Set.univ φ) (hφ_cont : Continuous φ)
    {CStar : Set H}
    (hCStar_sub : CStar ⊆ {x ∈ ⋂ i, C i | ∀ z ∈ ⋂ i, C i, φ x ≤ φ z})
    (hCStar_ne : CStar.Nonempty)
    {r₀ LBar : ℝ} (hr₀ : r₀ ∈ Set.Ioc (0 : ℝ) 1) (hLBar : 1 ≤ LBar)
    (hlip : ∀ x ∈ CStar, ∀ y : H, ‖x - y‖ ≤ r₀ → |φ x - φ y| ≤ LBar * ‖x - y‖)
    {Δ : ℝ} (hΔ : 0 < Δ) {qBar : ℕ}
    {Ω : ℕ → Finset (List ι)} {w : ℕ → List ι → ℝ}
    (hw : ∀ k, IsBoundedStringWeights Δ qBar (Ω k) (w k))
    {N : ℕ} {NSeq : ℕ → ℕ} {β : ℕ → ℕ → ℝ}
    {yInner s v : ℕ → ℕ → H} {y : ℕ → H}
    (halg : IsSubgradSuperDSAPSeq C φ Ω w N NSeq β yInner s v y) :
    ∃ yStar ∈ ⋂ i, C i, Tendsto y atTop (𝓝 yStar) ∧
      Xor (yStar ∈ {x ∈ ⋂ i, C i | ∀ z ∈ ⋂ i, C i, φ x ≤ φ z})
        (yStar ∉ {x ∈ ⋂ i, C i | ∀ z ∈ ⋂ i, C i, φ x ≤ φ z} ∧
          ∃ k₀ : ℕ, ∃ c₀ : ℝ, 0 < c₀ ∧ c₀ < 1 ∧
            ∀ x ∈ CStar, ∀ k ≥ k₀,
              ‖y (k + 1) - x‖ ^ 2 ≤
                ‖y k - x‖ ^ 2 - c₀ * ∑ n ∈ Finset.range (NSeq k), β k n ∧
              ‖y (k + 1) - x‖ ^ 2 ≤
                ‖y k - x‖ ^ 2 - c₀ * ∑ n ∈ Finset.Ico 1 (NSeq k), β k n ∧
              ‖y (k + 1) - x‖ ^ 2 < ‖y k - x‖ ^ 2) := by
  obtain ⟨yStar, hyStar_mem, hy_lim, hxor⟩ :=
    strict_fejer_monotone_superiorized_dsap_xor hne hclosed hconv hreg hφ_conv hφ_cont
      hCStar_sub hCStar_ne hr₀ hLBar hlip hΔ hw halg
  refine ⟨yStar, hyStar_mem, hy_lim, ?_⟩
  rcases hxor with ⟨hmin, _⟩ | ⟨⟨hnot_min, k₀, c₀, hc₀_pos, hc₀_lt, hdec⟩, _⟩
  · exact Or.inl ⟨hmin, fun h ↦ h.1 hmin⟩
  · refine Or.inr ⟨⟨hnot_min, k₀, c₀, hc₀_pos, hc₀_lt, fun x hx k hk ↦ ?_⟩, hnot_min⟩
    have hfull := hdec x hx k hk
    have hN_pos : 0 < NSeq k := halg.1 k |>.1
    have hsum_pos : 0 < ∑ n ∈ Finset.range (NSeq k), β k n :=
      Finset.sum_pos (fun n hn ↦ (halg.2.1 k n (Finset.mem_range.mp hn)).1)
        ⟨0, Finset.mem_range.mpr hN_pos⟩
    have hsub_ico : Finset.Ico 1 (NSeq k) ⊆ Finset.range (NSeq k) := fun n hn ↦
      Finset.mem_range.mpr (Finset.mem_Ico.mp hn).2
    have hico_le : ∑ n ∈ Finset.Ico 1 (NSeq k), β k n ≤ ∑ n ∈ Finset.range (NSeq k), β k n :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub_ico fun n hn _ ↦
        (halg.2.1 k n (Finset.mem_range.mp hn)).1.le
    have hmul_le : c₀ * ∑ n ∈ Finset.Ico 1 (NSeq k), β k n ≤
        c₀ * ∑ n ∈ Finset.range (NSeq k), β k n :=
      mul_le_mul_of_nonneg_left hico_le hc₀_pos.le
    have hprod_pos : 0 < c₀ * ∑ n ∈ Finset.range (NSeq k), β k n := mul_pos hc₀_pos hsum_pos
    exact ⟨hfull, by linarith, by linarith⟩

/-- **Finite-dimensional specialization** of Censor–Zaslavski's strict Fejér monotonicity theorem:
in `[FiniteDimensional ℝ H]`, bounded regularity of closed `C i` and continuity of globally convex
`φ : H → ℝ` hold automatically without explicit `IsBoundedlyRegularFamily` or `Continuous φ`
hypotheses. -/
theorem strict_fejer_monotone_superiorized_dsap_of_finiteDimensional [FiniteDimensional ℝ H]
    {ι : Type*} [Finite ι] {C : ι → Set H}
    (hne : ∀ i, (C i).Nonempty) (hclosed : ∀ i, IsClosed (C i)) (hconv : ∀ i, Convex ℝ (C i))
    {φ : H → ℝ} (hφ_conv : ConvexOn ℝ Set.univ φ)
    {CStar : Set H}
    (hCStar_sub : CStar ⊆ {x ∈ ⋂ i, C i | ∀ z ∈ ⋂ i, C i, φ x ≤ φ z})
    (hCStar_ne : CStar.Nonempty)
    {r₀ LBar : ℝ} (hr₀ : r₀ ∈ Set.Ioc (0 : ℝ) 1) (hLBar : 1 ≤ LBar)
    (hlip : ∀ x ∈ CStar, ∀ y : H, ‖x - y‖ ≤ r₀ → |φ x - φ y| ≤ LBar * ‖x - y‖)
    {Δ : ℝ} (hΔ : 0 < Δ) {qBar : ℕ}
    {Ω : ℕ → Finset (List ι)} {w : ℕ → List ι → ℝ}
    (hw : ∀ k, IsBoundedStringWeights Δ qBar (Ω k) (w k))
    {N : ℕ} {NSeq : ℕ → ℕ} {β : ℕ → ℕ → ℝ}
    {yInner s v : ℕ → ℕ → H} {y : ℕ → H}
    (halg : IsSubgradSuperDSAPSeq C φ Ω w N NSeq β yInner s v y) :
    ∃ yStar ∈ ⋂ i, C i, Tendsto y atTop (𝓝 yStar) ∧
      Xor (yStar ∈ {x ∈ ⋂ i, C i | ∀ z ∈ ⋂ i, C i, φ x ≤ φ z})
        (yStar ∉ {x ∈ ⋂ i, C i | ∀ z ∈ ⋂ i, C i, φ x ≤ φ z} ∧
          ∃ k₀ : ℕ, ∃ c₀ : ℝ, 0 < c₀ ∧ c₀ < 1 ∧
            ∀ x ∈ CStar, ∀ k ≥ k₀,
              ‖y (k + 1) - x‖ ^ 2 ≤
                ‖y k - x‖ ^ 2 - c₀ * ∑ n ∈ Finset.range (NSeq k), β k n ∧
              ‖y (k + 1) - x‖ ^ 2 < ‖y k - x‖ ^ 2) := by
  obtain ⟨x₀, hx₀⟩ := hCStar_ne
  have hinter_ne : (⋂ i, C i).Nonempty := ⟨x₀, (hCStar_sub hx₀).1⟩
  have hreg := isBoundedlyRegularFamily_finiteDimensional hclosed hinter_ne
  have hφ_cont : Continuous φ := hφ_conv.locallyLipschitz.continuous
  obtain ⟨yStar, hyStar_mem, hy_lim, hxor⟩ :=
    strict_fejer_monotone_superiorized_dsap_ico_and_strict hne hclosed hconv hreg hφ_conv hφ_cont
      hCStar_sub ⟨x₀, hx₀⟩ hr₀ hLBar hlip hΔ hw halg
  refine ⟨yStar, hyStar_mem, hy_lim, ?_⟩
  rcases hxor with ⟨h1, _⟩ | ⟨⟨hnot, k₀, c₀, hc₀_pos, hc₀_lt, hdec⟩, _⟩
  · exact Or.inl ⟨h1, fun h ↦ h.1 h1⟩
  · exact Or.inr ⟨⟨hnot, k₀, c₀, hc₀_pos, hc₀_lt, fun x hx k hk ↦
      ⟨(hdec x hx k hk).1, (hdec x hx k hk).2.2⟩⟩, hnot⟩

/-- **Compact-`CStar` finite-dimensional specialization**: in `[FiniteDimensional ℝ H]`, for any
globally convex `φ : H → ℝ` and any nonempty compact subset `CStar ⊆ CMin` (for example any
singleton `{xStar}` with `xStar ∈ CMin`), local Lipschitz continuity on a `1`-neighborhood of
`CStar` holds automatically via `ConvexOn.locallyLipschitz`, so neither `IsBoundedlyRegularFamily`
nor explicit `(r₀, LBar)` Lipschitz bounds need to be supplied. -/
theorem strict_fejer_monotone_superiorized_dsap_of_compact_finiteDimensional [FiniteDimensional ℝ H]
    {ι : Type*} [Finite ι] {C : ι → Set H}
    (hne : ∀ i, (C i).Nonempty) (hclosed : ∀ i, IsClosed (C i)) (hconv : ∀ i, Convex ℝ (C i))
    {φ : H → ℝ} (hφ_conv : ConvexOn ℝ Set.univ φ)
    {CStar : Set H}
    (hCStar_sub : CStar ⊆ {x ∈ ⋂ i, C i | ∀ z ∈ ⋂ i, C i, φ x ≤ φ z})
    (hCStar_ne : CStar.Nonempty) (hCStar_comp : IsCompact CStar)
    {Δ : ℝ} (hΔ : 0 < Δ) {qBar : ℕ}
    {Ω : ℕ → Finset (List ι)} {w : ℕ → List ι → ℝ}
    (hw : ∀ k, IsBoundedStringWeights Δ qBar (Ω k) (w k))
    {N : ℕ} {NSeq : ℕ → ℕ} {β : ℕ → ℕ → ℝ}
    {yInner s v : ℕ → ℕ → H} {y : ℕ → H}
    (halg : IsSubgradSuperDSAPSeq C φ Ω w N NSeq β yInner s v y) :
    ∃ yStar ∈ ⋂ i, C i, Tendsto y atTop (𝓝 yStar) ∧
      Xor (yStar ∈ {x ∈ ⋂ i, C i | ∀ z ∈ ⋂ i, C i, φ x ≤ φ z})
        (yStar ∉ {x ∈ ⋂ i, C i | ∀ z ∈ ⋂ i, C i, φ x ≤ φ z} ∧
          ∃ k₀ : ℕ, ∃ c₀ : ℝ, 0 < c₀ ∧ c₀ < 1 ∧
            ∀ x ∈ CStar, ∀ k ≥ k₀,
              ‖y (k + 1) - x‖ ^ 2 ≤
                ‖y k - x‖ ^ 2 - c₀ * ∑ n ∈ Finset.range (NSeq k), β k n ∧
              ‖y (k + 1) - x‖ ^ 2 < ‖y k - x‖ ^ 2) := by
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hCStar_comp.isBounded
  obtain ⟨K, hK⟩ := hφ_conv.locallyLipschitz.locallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_closedBall (0 : H) (|R| + 1))
  set LBar : ℝ := max 1 (K : ℝ)
  have hlip : ∀ x ∈ CStar, ∀ z : H, ‖x - z‖ ≤ 1 → |φ x - φ z| ≤ LBar * ‖x - z‖ := by
    intro x hx z hxz
    have hx_norm : ‖x‖ ≤ |R| + 1 := by linarith [hR x hx, le_abs_self R]
    have hz_norm : ‖z‖ ≤ |R| + 1 := by
      have htri : ‖z‖ ≤ ‖x‖ + ‖z - x‖ := by
        calc ‖z‖ = ‖x + (z - x)‖ := by congr 1; abel
          _ ≤ ‖x‖ + ‖z - x‖ := norm_add_le x (z - x)
      rw [norm_sub_rev] at htri; linarith [hR x hx, le_abs_self R]
    have hx_ball : x ∈ Metric.closedBall (0 : H) (|R| + 1) :=
      mem_closedBall_zero_iff.mpr hx_norm
    have hz_ball : z ∈ Metric.closedBall (0 : H) (|R| + 1) :=
      mem_closedBall_zero_iff.mpr hz_norm
    have hd := hK.dist_le_mul x hx_ball z hz_ball
    rw [Real.dist_eq, dist_eq_norm] at hd
    exact hd.trans (mul_le_mul_of_nonneg_right (le_max_right 1 (K : ℝ)) (norm_nonneg _))
  exact strict_fejer_monotone_superiorized_dsap_of_finiteDimensional hne hclosed hconv hφ_conv
    hCStar_sub hCStar_ne ⟨one_pos, le_rfl⟩ (le_max_left 1 (K : ℝ)) hlip hΔ hw halg

end CompleteHilbert
end SubgradSuperDSAP

/-! ### Concrete 2D Euclidean Strict Fejér Monotonicity Witnesses -/

section Witnesses

/-- Two non-parallel closed convex halfspace quadrants in `EuclideanSpace ℝ (Fin 2)` from
`\label{prop:sup_witnesses}`(1): `C 0 = [0, +∞) × [0, +∞)` and `C 1 = [0, +∞) × (-∞, 0]`, whose
intersection is the nonnegative horizontal half-axis `[0, +∞) × {0}`. -/
def strictFejerConstraintFin2 : Fin 2 → Set (EuclideanSpace ℝ (Fin 2))
  | 0 => {u | 0 ≤ u 0 ∧ 0 ≤ u 1}
  | 1 => {u | 0 ≤ u 0 ∧ u 1 ≤ 0}

/-- First-coordinate linear objective `φ(u₀, u₁) = u₀` on `EuclideanSpace ℝ (Fin 2)`, attaining its
unique constrained minimum over `⋂ i, strictFejerConstraintFin2 i = [0, +∞) × {0}` at `(0, 0)`. -/
def strictFejerObjFin2 (u : EuclideanSpace ℝ (Fin 2)) : ℝ := u 0

private lemma inner_fin2_sf (u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 := by
  simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial]; ring

private lemma strictFejerConstraintFin2_nonempty (i : Fin 2) :
    (strictFejerConstraintFin2 i).Nonempty := by
  fin_cases i <;> exact ⟨0, by simp [strictFejerConstraintFin2]⟩

private lemma strictFejerConstraintFin2_isClosed (i : Fin 2) :
    IsClosed (strictFejerConstraintFin2 i) := by
  fin_cases i
  · exact (isClosed_le continuous_const (PiLp.continuous_apply 2 _ 0)).inter
      (isClosed_le continuous_const (PiLp.continuous_apply 2 _ 1))
  · exact (isClosed_le continuous_const (PiLp.continuous_apply 2 _ 0)).inter
      (isClosed_le (PiLp.continuous_apply 2 _ 1) continuous_const)

private lemma strictFejerConstraintFin2_convex (i : Fin 2) :
    Convex ℝ (strictFejerConstraintFin2 i) := by
  fin_cases i
  · intro x hx y hy a b ha hb _
    exact ⟨add_nonneg (mul_nonneg ha hx.1) (mul_nonneg hb hy.1),
      add_nonneg (mul_nonneg ha hx.2) (mul_nonneg hb hy.2)⟩
  · intro x hx y hy a b ha hb _
    exact ⟨add_nonneg (mul_nonneg ha hx.1) (mul_nonneg hb hy.1),
      add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha hx.2)
        (mul_nonpos_of_nonneg_of_nonpos hb hy.2)⟩

private lemma metricProj_strictFejerConstraintFin2_zero (u : EuclideanSpace ℝ (Fin 2)) :
    Metric.nearestPointProj (strictFejerConstraintFin2 0) u =
      WithLp.toLp 2 ![max (u 0) 0, max (u 1) 0] := by
  symm
  rw [Metric.eq_nearestPointProj_iff_inner_le_zero (strictFejerConstraintFin2_nonempty 0)
    (strictFejerConstraintFin2_isClosed 0) (strictFejerConstraintFin2_convex 0)]
  refine ⟨⟨le_max_right _ _, le_max_right _ _⟩, fun y hy ↦ ?_⟩
  rw [inner_fin2_sf]
  change (u 0 - max (u 0) 0) * (y 0 - max (u 0) 0) +
    (u 1 - max (u 1) 0) * (y 1 - max (u 1) 0) ≤ 0
  have h0 : (u 0 - max (u 0) 0) * (y 0 - max (u 0) 0) ≤ 0 := by
    rcases le_total 0 (u 0) with hu | hu
    · rw [max_eq_left hu]; ring_nf; exact le_rfl
    · rw [max_eq_right hu]; nlinarith [hy.1]
  have h1 : (u 1 - max (u 1) 0) * (y 1 - max (u 1) 0) ≤ 0 := by
    rcases le_total 0 (u 1) with hu | hu
    · rw [max_eq_left hu]; ring_nf; exact le_rfl
    · rw [max_eq_right hu]; nlinarith [hy.2]
  linarith

private lemma metricProj_strictFejerConstraintFin2_one (u : EuclideanSpace ℝ (Fin 2)) :
    Metric.nearestPointProj (strictFejerConstraintFin2 1) u =
      WithLp.toLp 2 ![max (u 0) 0, min (u 1) 0] := by
  symm
  rw [Metric.eq_nearestPointProj_iff_inner_le_zero (strictFejerConstraintFin2_nonempty 1)
    (strictFejerConstraintFin2_isClosed 1) (strictFejerConstraintFin2_convex 1)]
  refine ⟨⟨le_max_right _ _, min_le_right _ _⟩, fun y hy ↦ ?_⟩
  rw [inner_fin2_sf]
  change (u 0 - max (u 0) 0) * (y 0 - max (u 0) 0) +
    (u 1 - min (u 1) 0) * (y 1 - min (u 1) 0) ≤ 0
  have h0 : (u 0 - max (u 0) 0) * (y 0 - max (u 0) 0) ≤ 0 := by
    rcases le_total 0 (u 0) with hu | hu
    · rw [max_eq_left hu]; ring_nf; exact le_rfl
    · rw [max_eq_right hu]; nlinarith [hy.1]
  have h1 : (u 1 - min (u 1) 0) * (y 1 - min (u 1) 0) ≤ 0 := by
    rcases le_total (u 1) 0 with hu | hu
    · rw [min_eq_left hu]; ring_nf; exact le_rfl
    · rw [min_eq_right hu]; nlinarith [hy.2]
  linarith

private lemma dsapOp_strictFejerConstraintFin2_kaczmarz (u : EuclideanSpace ℝ (Fin 2)) :
    stringAvgProj strictFejerConstraintFin2
      ({List.finRange 2} : Finset (List (Fin 2))) (fun _ ↦ 1) u =
      WithLp.toLp 2 ![max (u 0) 0, 0] := by
  rw [stringAvgProj_singleton, one_smul, show List.finRange 2 = [0, 1] from rfl,
    stringProj_cons, stringProj_cons,
    stringProj_nil, metricProj_strictFejerConstraintFin2_zero,
    metricProj_strictFejerConstraintFin2_one]
  ext i; fin_cases i
  · change max (max (u 0) 0) 0 = max (u 0) 0; exact max_eq_left (le_max_right (u 0) 0)
  · change min (max (u 1) 0) 0 = 0; exact min_eq_right (le_max_right (u 1) 0)

private lemma e0_mem_subdiff_strictFejerObjFin2 (y : EuclideanSpace ℝ (Fin 2)) :
    WithLp.toLp 2 ![(1 : ℝ), 0] ∈ hilbertSubdiff strictFejerObjFin2 y := by
  rw [mem_hilbertSubdiff_iff]; intro z; rw [inner_fin2_sf]
  change y 0 + (1 * (z 0 - y 0) + 0 * (z 1 - y 1)) ≤ z 0; linarith

private lemma zero_notMem_subdiff_strictFejerObjFin2 (y : EuclideanSpace ℝ (Fin 2)) :
    (0 : EuclideanSpace ℝ (Fin 2)) ∉ hilbertSubdiff strictFejerObjFin2 y := by
  rw [zero_mem_hilbertSubdiff_iff]; intro h
  have h1 := h (WithLp.toLp 2 ![y 0 - 1, 0]); change y 0 ≤ y 0 - 1 at h1; linarith

private lemma norm_e0_fin2 : ‖(WithLp.toLp 2 ![(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
  have hsq : ‖(WithLp.toLp 2 ![(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 1 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    change ‖(1 : ℝ)‖ ^ 2 + ‖(0 : ℝ)‖ ^ 2 = 1; norm_num
  nlinarith [norm_nonneg (WithLp.toLp 2 ![(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2))]

/-- Concrete 2D Euclidean witness for Algorithm 1 and `strict_fejer_monotone_superiorized_dsap`
(`\label{prop:sup_witnesses}`(1)): on `EuclideanSpace ℝ (Fin 2)` with `strictFejerConstraintFin2`,
`strictFejerObjFin2`, `CMin = {(0, 0)}`, `N = NSeq k = 1`, and `β k 0 = (2⁻¹) ^ (k + 1)`:
1. From `yA 0 = (1 / 2, 0)`, Algorithm 1 generates `yA (k + 1) = (0, 0)` and converges to
   `(0, 0) ∈ CMin` (realizing alternative `(a)`);
2. From `yB 0 = (2, 0)`, Algorithm 1 generates `yB k = (1 + (2⁻¹) ^ k, 0) → (1, 0) ∉ CMin` with
   strict Fejér monotonicity `‖yB (k + 1) - 0‖ ^ 2 ≤ ‖yB k - 0‖ ^ 2 - (1 / 2) * β k 0` for all `k`
   and strict global objective reduction `φ (1, 0) = 1 < 2 = φ (2, 0)` over the unperturbed DSAP
   fixed-point limit `(2, 0)` (realizing alternative `(b)` and demonstrating sharpness of the
   dichotomy). -/
theorem strict_fejer_superiorized_dsap_fin2_witness :
    let C := strictFejerConstraintFin2
    let φ := strictFejerObjFin2
    let Ω : ℕ → Finset (List (Fin 2)) := fun _ ↦ {List.finRange 2}
    let w : ℕ → List (Fin 2) → ℝ := fun _ _ ↦ 1
    let NSeq : ℕ → ℕ := fun _ ↦ 1
    let β : ℕ → ℕ → ℝ := fun k _ ↦ (2⁻¹ : ℝ) ^ (k + 1)
    let CMin : Set (EuclideanSpace ℝ (Fin 2)) :=
      {x ∈ ⋂ i, C i | ∀ z ∈ ⋂ i, C i, φ x ≤ φ z}
    CMin = {0} ∧
      (∃ yA yInnerA sA vA,
        yA 0 = WithLp.toLp 2 ![(1 / 2 : ℝ), 0] ∧
        IsSubgradSuperDSAPSeq C φ Ω w 1 NSeq β yInnerA sA vA yA ∧
        Tendsto yA atTop (𝓝 0) ∧ (0 : EuclideanSpace ℝ (Fin 2)) ∈ CMin) ∧
      (∃ yB yInnerB sB vB,
        yB 0 = WithLp.toLp 2 ![(2 : ℝ), 0] ∧
        IsSubgradSuperDSAPSeq C φ Ω w 1 NSeq β yInnerB sB vB yB ∧
        Tendsto yB atTop (𝓝 (WithLp.toLp 2 ![(1 : ℝ), 0])) ∧
        WithLp.toLp 2 ![(1 : ℝ), 0] ∈ ⋂ i, C i ∧
        WithLp.toLp 2 ![(1 : ℝ), 0] ∉ CMin ∧
        φ (WithLp.toLp 2 ![(1 : ℝ), 0]) < φ (WithLp.toLp 2 ![(2 : ℝ), 0]) ∧
        ∀ k : ℕ, ‖yB (k + 1) - 0‖ ^ 2 ≤ ‖yB k - 0‖ ^ 2 - (1 / 2 : ℝ) * β k 0 ∧
          ‖yB (k + 1) - 0‖ ^ 2 < ‖yB k - 0‖ ^ 2) := by
  intro C φ Ω w NSeq β CMin
  have hCMin_eq : CMin = {0} := by
    ext x; rw [mem_singleton_iff]
    constructor
    · rintro ⟨hx_inter, hx_min⟩
      have hx0 : 0 ≤ x 0 ∧ 0 ≤ x 1 := mem_iInter.mp hx_inter 0
      have hx1 : 0 ≤ x 0 ∧ x 1 ≤ 0 := mem_iInter.mp hx_inter 1
      have hle0 : x 0 ≤ 0 := hx_min 0 (mem_iInter.mpr fun i ↦ by fin_cases i <;> simp [C,
        strictFejerConstraintFin2])
      ext j; fin_cases j
      · exact le_antisymm hle0 hx0.1
      · exact le_antisymm hx1.2 hx0.2
    · rintro rfl
      refine ⟨mem_iInter.mpr fun i ↦ by fin_cases i <;> simp [C, strictFejerConstraintFin2],
        fun z hz ↦ (mem_iInter.mp hz 0).1⟩
  have hβ_sum : Summable (fun k ↦ ∑ n ∈ Finset.range (NSeq k), β k n) := by
    have hgeom : Summable (fun k : ℕ ↦ (1 / 2 : ℝ) * (2⁻¹ : ℝ) ^ k) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (1 / 2)
    refine hgeom.congr fun k ↦ ?_
    simp only [NSeq, Finset.range_one, Finset.sum_singleton, β, pow_succ]
    ring
  have hβ_bounds : ∀ k n, n < NSeq k → 0 < β k n ∧ β k n ≤ 1 := fun k n _ ↦
    ⟨by positivity, pow_le_one₀ (by norm_num) (by norm_num)⟩
  let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 : ℝ), 0]
  have hv_step : ∀ y : EuclideanSpace ℝ (Fin 2),
      @ite (EuclideanSpace ℝ (Fin 2)) ((0 : EuclideanSpace ℝ (Fin 2)) ∈ hilbertSubdiff φ y)
        (Classical.propDecidable _) 0 (-(‖e₀‖⁻¹ • e₀)) = -e₀ := fun y ↦ by
    rw [ite_eq_right (zero_notMem_subdiff_strictFejerObjFin2 y), norm_e0_fin2, inv_one, one_smul]
  refine ⟨hCMin_eq, ?_, ?_⟩
  · let yA : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦
      if k = 0 then WithLp.toLp 2 ![(1 / 2 : ℝ), 0] else 0
    let yInnerA : ℕ → ℕ → EuclideanSpace ℝ (Fin 2) := fun k n ↦
      if n = 0 then yA k else yA k + β k 0 • (-e₀)
    refine ⟨yA, yInnerA, (fun _ _ ↦ e₀), (fun _ _ ↦ -e₀), rfl,
      ⟨fun _ ↦ ⟨le_rfl, le_rfl⟩, hβ_bounds, hβ_sum, fun _ ↦ rfl, ?_, ?_⟩, ?_, ?_⟩
    · intro k n hn; obtain rfl : n = 0 := Nat.lt_one_iff.mp hn
      exact ⟨e0_mem_subdiff_strictFejerObjFin2 _, (hv_step _).symm, rfl⟩
    · intro k
      change yA (k + 1) = stringAvgProj C (Ω k) (w k) (yA k + β k 0 • (-e₀))
      rw [dsapOp_strictFejerConstraintFin2_kaczmarz]
      rcases k with _ | k
      · ext j; fin_cases j
        · change (0 : ℝ) = max (1 / 2 + (2⁻¹ : ℝ) ^ 1 * (-1)) 0; norm_num
        · rfl
      · ext j; fin_cases j
        · have hneg : (0 : ℝ) + (2⁻¹ : ℝ) ^ (k + 1 + 1) * (-1) ≤ 0 := by
            nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹) (k + 1 + 1)]
          change (0 : ℝ) = max ((0 : ℝ) + (2⁻¹ : ℝ) ^ (k + 1 + 1) * (-1)) 0
          exact (max_eq_right hneg).symm
        · rfl
    · refine tendsto_const_nhds.congr' ((eventually_ge_atTop 1).mono fun k hk ↦ ?_)
      simp [yA, Nat.ne_of_gt hk]
    · rw [hCMin_eq]; exact mem_singleton 0
  · let yB : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦ WithLp.toLp 2 ![1 + (2⁻¹ : ℝ) ^ k, 0]
    let yInnerB : ℕ → ℕ → EuclideanSpace ℝ (Fin 2) := fun k n ↦
      if n = 0 then yB k else yB k + β k 0 • (-e₀)
    have hyB0 : yB 0 = WithLp.toLp 2 ![(2 : ℝ), 0] := by ext j; fin_cases j <;> norm_num [yB]
    have halgB : IsSubgradSuperDSAPSeq C φ Ω w 1 NSeq β yInnerB (fun _ _ ↦ e₀)
        (fun _ _ ↦ -e₀) yB := by
      refine ⟨fun _ ↦ ⟨le_rfl, le_rfl⟩, hβ_bounds, hβ_sum, fun _ ↦ rfl, ?_, ?_⟩
      · intro k n hn; obtain rfl : n = 0 := Nat.lt_one_iff.mp hn
        exact ⟨e0_mem_subdiff_strictFejerObjFin2 _, (hv_step _).symm, rfl⟩
      · intro k
        change yB (k + 1) = stringAvgProj C (Ω k) (w k) (yB k + β k 0 • (-e₀))
        rw [dsapOp_strictFejerConstraintFin2_kaczmarz]
        ext j; fin_cases j
        · have heq : 1 + (2⁻¹ : ℝ) ^ k + (2⁻¹ : ℝ) ^ (k + 1) * (-1) =
              1 + (2⁻¹ : ℝ) ^ (k + 1) := by rw [pow_succ]; ring
          have hnn : 0 ≤ 1 + (2⁻¹ : ℝ) ^ (k + 1) := by positivity
          change 1 + (2⁻¹ : ℝ) ^ (k + 1) =
            max (1 + (2⁻¹ : ℝ) ^ k + (2⁻¹ : ℝ) ^ (k + 1) * (-1)) 0
          rw [heq, max_eq_left hnn]
        · rfl
    have htendB : Tendsto yB atTop (𝓝 e₀) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hnorm_k : ∀ k, ‖yB k - e₀‖ = (2⁻¹ : ℝ) ^ k := fun k ↦ by
        have hsq : ‖yB k - e₀‖ ^ 2 = ((2⁻¹ : ℝ) ^ k) ^ 2 := by
          rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
          change ‖(1 + (2⁻¹ : ℝ) ^ k) - 1‖ ^ 2 + ‖(0 : ℝ) - 0‖ ^ 2 = ((2⁻¹ : ℝ) ^ k) ^ 2
          rw [Real.norm_eq_abs, Real.norm_eq_abs, sq_abs]; ring
        have hp_nn : (0 : ℝ) ≤ (2⁻¹ : ℝ) ^ k := by positivity
        nlinarith [norm_nonneg (yB k - e₀)]
      have hpow0 : Tendsto (fun k : ℕ ↦ (2⁻¹ : ℝ) ^ k) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      exact hpow0.congr fun k ↦ (hnorm_k k).symm
    have he₀_inter : e₀ ∈ ⋂ i, C i :=
      mem_iInter.mpr fun i ↦ by fin_cases i <;> simp [e₀, C, strictFejerConstraintFin2]
    have he₀_not_min : e₀ ∉ CMin := by
      rw [hCMin_eq, mem_singleton_iff]; intro heq
      have h0 : e₀ 0 = 0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq
      change (1 : ℝ) = 0 at h0; norm_num at h0
    have hnorm_yB_sq : ∀ k, ‖yB k - 0‖ ^ 2 = (1 + (2⁻¹ : ℝ) ^ k) ^ 2 := fun k ↦ by
      rw [sub_zero, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
      change ‖1 + (2⁻¹ : ℝ) ^ k‖ ^ 2 + ‖(0 : ℝ)‖ ^ 2 = (1 + (2⁻¹ : ℝ) ^ k) ^ 2
      rw [Real.norm_eq_abs, sq_abs, norm_zero]; ring
    refine ⟨yB, yInnerB, (fun _ _ ↦ e₀), (fun _ _ ↦ -e₀), hyB0, halgB, htendB, he₀_inter,
      he₀_not_min, by change (1 : ℝ) < 2; norm_num, fun k ↦ ?_⟩
    rw [hnorm_yB_sq (k + 1), hnorm_yB_sq k]; dsimp [β]
    have hp_pos : (0 : ℝ) < (2⁻¹ : ℝ) ^ (k + 1) := by positivity
    rw [show (2⁻¹ : ℝ) ^ k = 2 * (2⁻¹ : ℝ) ^ (k + 1) by rw [pow_succ]; ring]
    constructor <;> nlinarith [sq_nonneg ((2⁻¹ : ℝ) ^ (k + 1))]
end Witnesses

end Optimization
