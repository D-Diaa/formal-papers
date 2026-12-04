module

public import PaperLib.Geometry.Symplectic.ClarkeContactTorunczykCore.TorunczykCompactCore
public import PaperLib.Topology.InfiniteDimensionalManifolds.ModelSpace

import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Order.IntermediateValue

/-!
# Hilbert-Space $Z$-Sets, $\sigma$-$Z$-Sets, and Non-Compact Toruńczyk Core

This module develops the non-compact infinite-dimensional topology core underlying
Toruńczyk's $\ell_2$-manifold characterization and the Curtis–Dobrowolski–Mogilski
classification of $\sigma$-compact convex sets in Fréchet spaces.

Using the explicit right-shift affine nonvanishing homotopy on separable Hilbert space
$\ell_2 = \ell^2(\mathbb{N}, \mathbb{R})$ (`TopologicalSpace.ell2Space`), we construct
arbitrarily small continuous self-maps of $\ell_2$ avoiding the origin and arbitrary small
balls, and deduce via isometric tail projections that every compact subset and every
finite-dimensional coordinate subspace of $\ell_2$ is a $Z$-set. Introducing $\sigma$-$Z$-sets
(`IsSigmaZSet`), we establish their Baire-meagerness, product stability, and homeomorphism
invariance, and prove that every $\sigma$-compact subset of $\ell_2$ (including $\ell_2^f$),
the Curtis–Dobrowolski–Mogilski model set $\ell_2^f \times Q \subseteq \ell_2 \times Q$, and
the pseudo-boundary $B(Q) \subseteq Q$ are $\sigma$-$Z$-sets, alongside sharp finite-dimensional
counterexamples on $\mathbb{R}$.

All proofs use only standard Lean axioms.

## Main definitions

* `PaperLib.SymplecticFloer.ClarkeContactTorunczykCore.IsSigmaZSet`: countable unions of
  $Z$-sets in a pseudo-metric space.

## Main results

* `PaperLib.SymplecticFloer.ClarkeContactTorunczykCore.isSigmaZSet_empty`,
  `IsZSet.isSigmaZSet`, `IsSigmaZSet.union`, `isSigmaZSet_iUnion`,
  `IsSigmaZSet.of_homeomorph`, `IsSigmaZSet.prod_left`, `IsSigmaZSet.prod_right`,
  `IsSigmaZSet.dense_compl`, `IsSigmaZSet.ne_univ`:
  structural API and Baire-category density of complements for $\sigma$-$Z$-sets.
* `PaperLib.SymplecticFloer.ClarkeContactTorunczykCore.exists_avoid_zero_ell2Space`,
  `exists_avoid_ball_ell2Space`:
  explicit continuous $\varepsilon$-approximations of $\mathrm{id}_{\ell_2}$ missing the
  origin and small balls via the right-shift affine homotopy.
* `PaperLib.SymplecticFloer.ClarkeContactTorunczykCore.isZSet_singleton_ell2Space`,
  `isZSet_tailZeroSubspace_ell2Space`, `isZSet_of_isCompact_ell2Space`,
  `isSigmaZSet_of_isSigmaCompact_ell2Space`, `isSigmaZSet_finiteSupportL2`,
  `isSigmaZSet_finiteSupportL2_prod_hilbertCube`,
  `isSigmaZSet_hilbertCubePseudoBoundary`:
  $Z$-set and $\sigma$-$Z$-set theorems on $\ell_2$, $\ell_2 \times Q$, and $Q$.
* `PaperLib.SymplecticFloer.ClarkeContactTorunczykCore.not_isZSet_singleton_real`,
  `not_isSigmaZSet_univ_ell2Space`:
  sharpness witnesses contrasting $\ell_2$ with $\mathbb{R}$ and ruling out $\mathrm{univ}$.

## References

* H. Toruńczyk, *Characterizing Hilbert space topology*, Fund. Math. 111 (1981), 247–262.
* D. W. Curtis, T. Dobrowolski, and J. Mogilski, *Some applications of the topological
  characterizations of the sigma-compact spaces $l_2^f$ and $\Sigma$*, Trans. Amer. Math.
  Soc. 284 (1984), 837–846.
* C. Bessaga and A. Pełczyński, *Selected Topics in Infinite-Dimensional Topology*,
  Monografie Matematyczne 58, PWN, Warsaw (1975).
* J. van Mill, *Infinite-Dimensional Topology: Prerequisites and Introduction*,
  North-Holland Mathematical Library 43, Elsevier (1989).
-/

public section

universe u v

namespace PaperLib.SymplecticFloer.ClarkeContactTorunczykCore

open Filter Metric Set TopologicalSpace Topology
open scoped ENNReal NNReal PiCountable

/-! ### 1. $\sigma$-$Z$-sets in pseudo-metric spaces -/

section SigmaZSets

variable {X : Type u} {Y : Type v} [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-- A subset $S$ of a pseudo-metric space $X$ is a *$\sigma$-$Z$-set* if it is a countable
union of $Z$-sets. -/
def IsSigmaZSet (S : Set X) : Prop :=
  ∃ A : ℕ → Set X, (∀ n, IsZSet (A n)) ∧ S = ⋃ n, A n

/-- Characterization of `IsSigmaZSet`. -/
lemma isSigmaZSet_iff {S : Set X} :
    IsSigmaZSet S ↔ ∃ A : ℕ → Set X, (∀ n, IsZSet (A n)) ∧ S = ⋃ n, A n := Iff.rfl

/-- The empty set is a $\sigma$-$Z$-set. -/
@[simp]
theorem isSigmaZSet_empty : IsSigmaZSet (∅ : Set X) :=
  ⟨fun _ ↦ ∅, fun _ ↦ isZSet_empty, by simp⟩

/-- Every $Z$-set is a $\sigma$-$Z$-set. -/
theorem IsZSet.isSigmaZSet {A : Set X} (hA : IsZSet A) : IsSigmaZSet A :=
  ⟨fun _ ↦ A, fun _ ↦ hA, (iUnion_const A).symm⟩

/-- A binary union of $\sigma$-$Z$-sets is a $\sigma$-$Z$-set. -/
theorem IsSigmaZSet.union {S T : Set X} (hS : IsSigmaZSet S) (hT : IsSigmaZSet T) :
    IsSigmaZSet (S ∪ T) := by
  obtain ⟨A, hA, rfl⟩ := hS
  obtain ⟨B, hB, rfl⟩ := hT
  refine ⟨fun n ↦ if n % 2 = 0 then A (n / 2) else B (n / 2), fun n ↦ ?_, ?_⟩
  · dsimp only
    split_ifs
    · exact hA _
    · exact hB _
  · ext x
    simp only [mem_union, mem_iUnion]
    constructor
    · rintro (⟨k, hk⟩ | ⟨k, hk⟩)
      · exact ⟨2 * k, by simp [hk]⟩
      · have hdiv : (2 * k + 1) / 2 = k := by omega
        exact ⟨2 * k + 1, by simp [hdiv, hk]⟩
    · rintro ⟨n, hn⟩
      split_ifs at hn with h
      · exact Or.inl ⟨n / 2, hn⟩
      · exact Or.inr ⟨n / 2, hn⟩

/-- A countable union of $\sigma$-$Z$-sets is a $\sigma$-$Z$-set. -/
theorem isSigmaZSet_iUnion {S : ℕ → Set X} (hS : ∀ n, IsSigmaZSet (S n)) :
    IsSigmaZSet (⋃ n, S n) := by
  choose A hA hSeq using hS
  refine ⟨fun k ↦ A (Nat.unpair k).1 (Nat.unpair k).2, fun k ↦ hA _ _, ?_⟩
  ext x
  simp only [mem_iUnion]
  constructor
  · rintro ⟨n, hx⟩
    rw [hSeq n, mem_iUnion] at hx
    obtain ⟨m, hm⟩ := hx
    exact ⟨Nat.pair n m, by simpa [Nat.unpair_pair] using hm⟩
  · rintro ⟨k, hk⟩
    exact ⟨(Nat.unpair k).1, by rw [hSeq]; exact mem_iUnion.mpr ⟨(Nat.unpair k).2, hk⟩⟩

/-- Homeomorphic images of $\sigma$-$Z$-sets between compact pseudo-metric spaces are
$\sigma$-$Z$-sets. -/
theorem IsSigmaZSet.of_homeomorph [CompactSpace X] (e : X ≃ₜ Y) {S : Set X}
    (hS : IsSigmaZSet S) : IsSigmaZSet (e '' S) := by
  obtain ⟨A, hA, rfl⟩ := hS
  exact ⟨fun n ↦ e '' A n, fun n ↦ (hA n).of_homeomorph e, image_iUnion⟩

/-- If $S \subseteq X$ is a $\sigma$-$Z$-set, then $S \times \mathrm{univ}$ is a
$\sigma$-$Z$-set in $X \times Y$. -/
theorem IsSigmaZSet.prod_left {S : Set X} (hS : IsSigmaZSet S) :
    IsSigmaZSet (S ×ˢ (Set.univ : Set Y)) := by
  obtain ⟨A, hA, rfl⟩ := hS
  exact ⟨fun n ↦ A n ×ˢ Set.univ, fun n ↦ isZSet_prod_left_of_isZSet (hA n),
    iUnion_prod_const⟩

/-- If $T \subseteq Y$ is a $\sigma$-$Z$-set, then $\mathrm{univ} \times T$ is a
$\sigma$-$Z$-set in $X \times Y$. -/
theorem IsSigmaZSet.prod_right {T : Set Y} (hT : IsSigmaZSet T) :
    IsSigmaZSet ((Set.univ : Set X) ×ˢ T) := by
  obtain ⟨B, hB, rfl⟩ := hT
  exact ⟨fun n ↦ Set.univ ×ˢ B n, fun n ↦ isZSet_prod_right_of_isZSet (hB n),
    Set.prod_iUnion⟩

/-- In a Baire space, the complement of every $\sigma$-$Z$-set is dense. -/
theorem IsSigmaZSet.dense_compl [BaireSpace X] {S : Set X} (hS : IsSigmaZSet S) :
    Dense Sᶜ := by
  obtain ⟨A, hA, rfl⟩ := hS
  rw [compl_iUnion]
  refine dense_iInter_of_isOpen (fun n ↦ (hA n).isClosed.isOpen_compl) fun n ↦ ?_
  have hint : interior (A n) = ∅ := by
    have hnd := (hA n).isNowhereDense
    rw [IsNowhereDense, (hA n).isClosed.closure_eq] at hnd
    exact hnd
  rw [dense_iff_closure_eq, closure_compl, hint, compl_empty]

/-- In a nonempty Baire space, `Set.univ` is never a $\sigma$-$Z$-set. -/
theorem IsSigmaZSet.ne_univ [BaireSpace X] [Nonempty X] {S : Set X} (hS : IsSigmaZSet S) :
    S ≠ Set.univ := by
  intro h
  have hd : Dense (∅ : Set X) := by simpa [h] using hS.dense_compl
  obtain ⟨x⟩ := ‹Nonempty X›
  have hx := hd x
  simp at hx

end SigmaZSets

/-! ### 2. Shift-homotopy avoidance and tail projections on $\ell_2$ -/

section Ell2ShiftAndTail

private lemma memℓp_shift_add {x : ell2Space} (N : ℕ) :
    Memℓp (fun k : ℕ ↦ x (k + N)) 2 := by
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
  have hx := (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).mp x.2
  exact (summable_nat_add_iff N).mpr hx

private lemma memℓp_tailLift {y : ell2Space} (N : ℕ) :
    Memℓp (fun k : ℕ ↦ if N ≤ k then y (k - N) else 0) 2 := by
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
  have hy := (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).mp y.2
  rw [← summable_nat_add_iff N]
  refine hy.congr fun k ↦ ?_
  simp

private lemma norm_lp_eq_sqrt_tsum (x : ell2Space) :
    ‖x‖ = Real.sqrt (∑' k : ℕ, ‖x k‖ ^ 2) := by
  rw [lp.norm_eq_tsum_rpow (by norm_num : 0 < (2 : ℝ≥0∞).toReal), Real.sqrt_eq_rpow]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]

private lemma tsum_sq_tailLift (N : ℕ) (y : ell2Space) :
    (∑' k : ℕ, ‖if N ≤ k then y (k - N) else 0‖ ^ 2) = ∑' k : ℕ, ‖y k‖ ^ 2 := by
  have hsum : Summable (fun k : ℕ ↦ ‖if N ≤ k then y (k - N) else 0‖ ^ 2) := by
    have h := (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).mp (memℓp_tailLift (y := y) N)
    simpa [ENNReal.toReal_ofNat, Real.rpow_two] using h
  rw [← hsum.sum_add_tsum_nat_add N]
  have hzero : ∑ k ∈ Finset.range N, ‖if N ≤ k then y (k - N) else 0‖ ^ 2 = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hlt : ¬ N ≤ k := not_le.mpr (Finset.mem_range.mp hk)
    simp [hlt]
  rw [hzero, zero_add]
  refine tsum_congr fun k ↦ ?_
  simp

private lemma tsum_sq_tailDrop_le (N : ℕ) (x : ell2Space) :
    (∑' k : ℕ, ‖x (k + N)‖ ^ 2) ≤ ∑' k : ℕ, ‖x k‖ ^ 2 := by
  have hx : Summable (fun k : ℕ ↦ ‖x k‖ ^ 2) := by
    have h := (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).mp x.2
    simpa [ENNReal.toReal_ofNat, Real.rpow_two] using h
  rw [← hx.sum_add_tsum_nat_add N]
  exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

private noncomputable def tailLiftLM (N : ℕ) : ell2Space →ₗ[ℝ] ell2Space where
  toFun y := ⟨fun k ↦ if N ≤ k then y (k - N) else 0, memℓp_tailLift N⟩
  map_add' y₁ y₂ := by
    ext k
    change (if N ≤ k then (y₁ + y₂) (k - N) else 0) =
      (if N ≤ k then y₁ (k - N) else 0) + (if N ≤ k then y₂ (k - N) else 0)
    split_ifs <;> simp
  map_smul' c y := by
    ext k
    change (if N ≤ k then (c • y) (k - N) else 0) =
      c * (if N ≤ k then y (k - N) else 0)
    split_ifs <;> simp

private noncomputable def tailLiftLI (N : ℕ) : ell2Space →ₗᵢ[ℝ] ell2Space :=
  { tailLiftLM N with
    norm_map' := fun y ↦ by
      rw [norm_lp_eq_sqrt_tsum, norm_lp_eq_sqrt_tsum]
      exact congrArg Real.sqrt (tsum_sq_tailLift N y) }

private lemma tailLiftLI_apply (N : ℕ) (y : ell2Space) (k : ℕ) :
    tailLiftLI N y k = if N ≤ k then y (k - N) else 0 := rfl

private noncomputable def tailDropCLM (N : ℕ) : ell2Space →L[ℝ] ell2Space :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ ⟨fun k ↦ x (k + N), memℓp_shift_add N⟩
      map_add' := fun _ _ ↦ by ext k; rfl
      map_smul' := fun _ _ ↦ by ext k; rfl }
    1
    (fun x ↦ by
      rw [one_mul, norm_lp_eq_sqrt_tsum, norm_lp_eq_sqrt_tsum]
      exact Real.sqrt_le_sqrt (tsum_sq_tailDrop_le N x))

private lemma tailDropCLM_apply (N : ℕ) (x : ell2Space) (k : ℕ) :
    tailDropCLM N x k = x (k + N) := rfl

private lemma tailDropCLM_tailLiftLI (N : ℕ) (y : ell2Space) :
    tailDropCLM N (tailLiftLI N y) = y := by
  ext k
  rw [tailDropCLM_apply, tailLiftLI_apply]
  simp

private lemma norm_tailDropCLM_le (N : ℕ) (x : ell2Space) :
    ‖tailDropCLM N x‖ ≤ ‖x‖ := by
  rw [norm_lp_eq_sqrt_tsum, norm_lp_eq_sqrt_tsum]
  exact Real.sqrt_le_sqrt (tsum_sq_tailDrop_le N x)

private lemma tendsto_norm_tailDropCLM (x : ell2Space) :
    Tendsto (fun N : ℕ ↦ ‖tailDropCLM N x‖) atTop (𝓝 0) := by
  have hx : Summable (fun k : ℕ ↦ ‖x k‖ ^ 2) := by
    have h := (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).mp x.2
    simpa [ENNReal.toReal_ofNat, Real.rpow_two] using h
  have hsq : Tendsto (fun N : ℕ ↦ ∑' k : ℕ, ‖x (k + N)‖ ^ 2) atTop (𝓝 0) := by
    have hsub : Tendsto (fun N : ℕ ↦ (∑' k : ℕ, ‖x k‖ ^ 2) - ∑ k ∈ Finset.range N, ‖x k‖ ^ 2)
        atTop (𝓝 ((∑' k : ℕ, ‖x k‖ ^ 2) - ∑' k : ℕ, ‖x k‖ ^ 2)) :=
      tendsto_const_nhds.sub hx.hasSum.tendsto_sum_nat
    rw [sub_self] at hsub
    refine hsub.congr fun N ↦ ?_
    have hsplit := hx.sum_add_tsum_nat_add N
    linarith
  have hsqrt :
      Tendsto (fun N : ℕ ↦ Real.sqrt (∑' k : ℕ, ‖x (k + N)‖ ^ 2)) atTop (𝓝 (Real.sqrt 0)) :=
    (Real.continuous_sqrt.tendsto 0).comp hsq
  rw [Real.sqrt_zero] at hsqrt
  exact hsqrt.congr fun N ↦ (norm_lp_eq_sqrt_tsum (tailDropCLM N x)).symm

private noncomputable def rightShiftEll2 : ell2Space →ₗᵢ[ℝ] ell2Space :=
  tailLiftLI 1

private lemma rightShiftEll2_zero (w : ell2Space) : rightShiftEll2 w 0 = 0 := by
  change (if 1 ≤ 0 then w (0 - 1) else 0) = 0
  simp

private lemma rightShiftEll2_succ (w : ell2Space) (k : ℕ) :
    rightShiftEll2 w (k + 1) = w k := by
  change (if 1 ≤ k + 1 then w (k + 1 - 1) else 0) = w k
  simp

private lemma eq_zero_of_affine_rightShift_eq_zero {t : ℝ} (ht1 : t ≤ 1)
    {w : ell2Space} (h : (1 - t) • w + t • rightShiftEll2 w = 0) : w = 0 := by
  rcases ht1.eq_or_lt with rfl | ht_lt
  · simp only [sub_self, zero_smul, zero_add, one_smul] at h
    exact rightShiftEll2.injective (by simpa using h)
  · have h1t : 0 < 1 - t := sub_pos.mpr ht_lt
    ext k
    induction k with
    | zero =>
      have h0 := congrArg (fun u : ell2Space ↦ u 0) h
      simp only [lp.coeFn_add, Pi.add_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
        rightShiftEll2_zero, mul_zero, add_zero, lp.coeFn_zero, Pi.zero_apply] at h0
      exact (mul_eq_zero.mp h0).resolve_left h1t.ne'
    | succ k ih =>
      have hk := congrArg (fun u : ell2Space ↦ u (k + 1)) h
      simp only [lp.coeFn_add, Pi.add_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
        rightShiftEll2_succ, lp.coeFn_zero, Pi.zero_apply] at hk
      rw [ih, lp.coeFn_zero, Pi.zero_apply, mul_zero, add_zero] at hk
      exact (mul_eq_zero.mp hk).resolve_left h1t.ne'

private noncomputable def avoidZeroMap (δ : ℝ) (w : ell2Space) : ell2Space :=
  let t : ℝ := max 0 (min 1 (2 - ‖w‖ / δ))
  let s : ℝ := max 0 (δ - ‖w‖)
  (1 - t) • w + t • rightShiftEll2 w + s • lp.single (E := fun _ : ℕ ↦ ℝ) 2 0 (1 : ℝ)

private lemma continuous_avoidZeroMap (δ : ℝ) : Continuous (avoidZeroMap δ) := by
  unfold avoidZeroMap
  have ht : Continuous fun w : ell2Space ↦ max (0 : ℝ) (min 1 (2 - ‖w‖ / δ)) :=
    continuous_const.max (continuous_const.min (continuous_const.sub (continuous_norm.div_const δ)))
  have hs : Continuous fun w : ell2Space ↦ max (0 : ℝ) (δ - ‖w‖) :=
    continuous_const.max (continuous_const.sub continuous_norm)
  exact (((continuous_const.sub ht).smul continuous_id).add
    (ht.smul rightShiftEll2.continuous)).add (hs.smul continuous_const)

private lemma avoidZeroMap_ne_zero {δ : ℝ} (hδ : 0 < δ) (w : ell2Space) :
    avoidZeroMap δ w ≠ 0 := by
  intro h0
  dsimp only [avoidZeroMap] at h0
  set t : ℝ := max 0 (min 1 (2 - ‖w‖ / δ))
  set s : ℝ := max 0 (δ - ‖w‖)
  by_cases hw : ‖w‖ < δ
  · have ht1 : t = 1 := by
      have hge : 1 ≤ 2 - ‖w‖ / δ := by
        have : ‖w‖ / δ < 1 := (div_lt_one hδ).mpr hw
        linarith
      simp only [t, min_eq_left hge, max_eq_right zero_le_one]
    have hs_pos : 0 < s := by
      simp only [s, lt_max_iff]
      exact Or.inr (sub_pos.mpr hw)
    rw [ht1, sub_self, zero_smul, zero_add, one_smul] at h0
    have hcoord := congrArg (fun u : ell2Space ↦ u 0) h0
    simp only [lp.coeFn_add, Pi.add_apply, rightShiftEll2_zero, zero_add, lp.coeFn_smul,
      Pi.smul_apply, smul_eq_mul, lp.single_apply, Pi.single_eq_same, mul_one, lp.coeFn_zero,
      Pi.zero_apply] at hcoord
    exact hs_pos.ne' hcoord
  · push Not at hw
    have hs0 : s = 0 := max_eq_left (sub_nonpos.mpr hw)
    rw [hs0, zero_smul, add_zero] at h0
    have hw0 : w = 0 := eq_zero_of_affine_rightShift_eq_zero
      (max_le zero_le_one (min_le_left 1 _)) h0
    rw [hw0, norm_zero] at hw
    linarith

private lemma norm_avoidZeroMap_sub_le {δ : ℝ} (hδ : 0 < δ) (w : ell2Space) :
    ‖avoidZeroMap δ w - w‖ ≤ 4 * δ := by
  dsimp only [avoidZeroMap]
  set t : ℝ := max 0 (min 1 (2 - ‖w‖ / δ))
  set s : ℝ := max 0 (δ - ‖w‖)
  have ht0 : 0 ≤ t := le_max_left 0 _
  have ht1 : t ≤ 1 := max_le zero_le_one (min_le_left 1 _)
  have hs0 : 0 ≤ s := le_max_left 0 _
  have heq : (1 - t) • w + t • rightShiftEll2 w +
      s • lp.single (E := fun _ : ℕ ↦ ℝ) 2 0 (1 : ℝ) - w =
      t • (rightShiftEll2 w - w) + s • lp.single (E := fun _ : ℕ ↦ ℝ) 2 0 (1 : ℝ) := by
    module
  rw [heq]
  have he0 : ‖lp.single (E := fun _ : ℕ ↦ ℝ) 2 0 (1 : ℝ)‖ = 1 := by
    rw [lp.norm_single (by norm_num)]; norm_num
  have hdiff : ‖rightShiftEll2 w - w‖ ≤ 2 * ‖w‖ := by
    calc ‖rightShiftEll2 w - w‖ ≤ ‖rightShiftEll2 w‖ + ‖w‖ := norm_sub_le _ _
      _ = ‖w‖ + ‖w‖ := by rw [rightShiftEll2.norm_map]
      _ = 2 * ‖w‖ := by ring
  have htri : ‖t • (rightShiftEll2 w - w) + s • lp.single (E := fun _ : ℕ ↦ ℝ) 2 0 (1 : ℝ)‖ ≤
      t * (2 * ‖w‖) + s := by
    calc ‖t • (rightShiftEll2 w - w) + s • lp.single (E := fun _ : ℕ ↦ ℝ) 2 0 (1 : ℝ)‖
        ≤ ‖t • (rightShiftEll2 w - w)‖ + ‖s • lp.single (E := fun _ : ℕ ↦ ℝ) 2 0 (1 : ℝ)‖ :=
          norm_add_le _ _
      _ = t * ‖rightShiftEll2 w - w‖ + s := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ht0, Real.norm_of_nonneg hs0, he0, mul_one]
      _ ≤ t * (2 * ‖w‖) + s := by gcongr
  refine htri.trans ?_
  by_cases hw2 : 2 * δ ≤ ‖w‖
  · have ht_zero : t = 0 := max_eq_left ((min_le_right 1 _).trans
      (by have : 2 ≤ ‖w‖ / δ := (le_div_iff₀ hδ).mpr hw2; linarith))
    have hs_zero : s = 0 := max_eq_left (by linarith)
    rw [ht_zero, hs_zero]
    linarith
  · push Not at hw2
    by_cases hw1 : δ ≤ ‖w‖
    · have hs_zero : s = 0 := max_eq_left (sub_nonpos.mpr hw1)
      have : t * (2 * ‖w‖) ≤ 1 * (2 * ‖w‖) :=
        mul_le_mul_of_nonneg_right ht1 (by positivity)
      rw [hs_zero]
      linarith
    · push Not at hw1
      have hs_le : s ≤ δ := max_le hδ.le (by linarith [norm_nonneg w])
      have : t * (2 * ‖w‖) ≤ 1 * (2 * ‖w‖) :=
        mul_le_mul_of_nonneg_right ht1 (by positivity)
      linarith

/-- **Origin avoidance in $\ell_2$**: for every $\varepsilon > 0$ there is a continuous
self-map of $\ell_2$ moving every point by less than $\varepsilon$ and missing the origin. -/
theorem exists_avoid_zero_ell2Space {ε : ℝ} (hε : 0 < ε) :
    ∃ g : ell2Space → ell2Space,
      Continuous g ∧ (∀ w : ell2Space, ‖g w - w‖ < ε) ∧ (∀ w : ell2Space, g w ≠ 0) := by
  refine ⟨avoidZeroMap (ε / 5), continuous_avoidZeroMap _, fun w ↦ ?_,
    avoidZeroMap_ne_zero (by positivity)⟩
  have hle := norm_avoidZeroMap_sub_le (by positivity : 0 < ε / 5) w
  linarith

/-- **Small-ball avoidance in $\ell_2$**: for every $\varepsilon > 0$ and every
$0 < \eta < \varepsilon / 2$, there is a continuous self-map of $\ell_2$ moving every point
by less than $\varepsilon$ whose image lies outside the open ball $B(0, \eta)$. -/
theorem exists_avoid_ball_ell2Space {ε η : ℝ} (hε : 0 < ε) (hη0 : 0 < η) (hη : η < ε / 2) :
    ∃ h : ell2Space → ell2Space,
      Continuous h ∧ (∀ w : ell2Space, ‖h w - w‖ < ε) ∧ (∀ w : ell2Space, η ≤ ‖h w‖) := by
  obtain ⟨g, hg_cont, hg_close, hg_ne⟩ := exists_avoid_zero_ell2Space (show 0 < ε / 2 by positivity)
  let h : ell2Space → ell2Space := fun w ↦ max (1 : ℝ) (η / ‖g w‖) • g w
  have hg_norm_pos : ∀ w, 0 < ‖g w‖ := fun w ↦ norm_pos_iff.mpr (hg_ne w)
  have hh_cont : Continuous h :=
    (continuous_const.max (continuous_const.div hg_cont.norm fun w ↦ (hg_norm_pos w).ne')).smul
      hg_cont
  refine ⟨h, hh_cont, fun w ↦ ?_, fun w ↦ ?_⟩
  · have hstep : ‖h w - g w‖ ≤ η := by
      dsimp only [h]
      rw [show max (1 : ℝ) (η / ‖g w‖) • g w - g w = (max (1 : ℝ) (η / ‖g w‖) - 1) • g w by module,
        norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr (le_max_left 1 _))]
      rcases le_total 1 (η / ‖g w‖) with h1 | h1
      · rw [max_eq_right h1, sub_mul, div_mul_cancel₀ _ (hg_norm_pos w).ne', one_mul]
        linarith [hg_norm_pos w]
      · rw [max_eq_left h1, sub_self, zero_mul]
        exact hη0.le
    calc ‖h w - w‖ = ‖(h w - g w) + (g w - w)‖ := by congr 1; abel
      _ ≤ ‖h w - g w‖ + ‖g w - w‖ := norm_add_le _ _
      _ < η + ε / 2 := add_lt_add_of_le_of_lt hstep (hg_close w)
      _ < ε := by linarith
  · dsimp only [h]
    rw [norm_smul, Real.norm_of_nonneg (zero_le_one.trans (le_max_left 1 _))]
    rcases le_total 1 (η / ‖g w‖) with h1 | h1
    · rw [max_eq_right h1, div_mul_cancel₀ _ (hg_norm_pos w).ne']
    · rw [max_eq_left h1, one_mul]
      exact (div_le_one (hg_norm_pos w)).mp h1

end Ell2ShiftAndTail

/-! ### 3. $Z$-sets and $\sigma$-$Z$-sets in $\ell_2$, $\ell_2 \times Q$, and $Q$ -/

section Ell2AndHilbertCubeZSets

/-- Every singleton in $\ell_2$ is a $Z$-set. -/
theorem isZSet_singleton_ell2Space (x₀ : ell2Space) : IsZSet ({x₀} : Set ell2Space) := by
  refine isZSet_iff.mpr ⟨isClosed_singleton, fun ε hε ↦ ?_⟩
  obtain ⟨g, hg_cont, hg_close, hg_ne⟩ := exists_avoid_zero_ell2Space hε
  refine ⟨fun x ↦ x₀ + g (x - x₀),
    continuous_const.add (hg_cont.comp (continuous_id.sub continuous_const)), fun x ↦ ?_, ?_⟩
  · rw [dist_eq_norm, show x₀ + g (x - x₀) - x = g (x - x₀) - (x - x₀) by abel]
    exact hg_close (x - x₀)
  · rw [Set.disjoint_left]
    rintro _ ⟨x, rfl⟩ hx
    have hmem : x₀ + g (x - x₀) = x₀ := mem_singleton_iff.mp hx
    have h0 : g (x - x₀) = 0 := by
      have := congrArg (fun u ↦ u - x₀) hmem
      simpa using this
    exact hg_ne (x - x₀) h0

/-- For every $N \in \mathbb{N}$, the coordinate subspace $\{x \in \ell_2 \mid \forall k \ge N,\;
x_k = 0\}$ is a $Z$-set in $\ell_2$. -/
theorem isZSet_tailZeroSubspace_ell2Space (N : ℕ) :
    IsZSet {x : ell2Space | ∀ k : ℕ, N ≤ k → x k = 0} := by
  have hclosed : IsClosed {x : ell2Space | ∀ k : ℕ, N ≤ k → x k = 0} := by
    have heq : {x : ell2Space | ∀ k : ℕ, N ≤ k → x k = 0} =
        ⋂ k : ℕ, ⋂ (_ : N ≤ k), {x : ell2Space | x k = 0} := by
      ext x; simp
    rw [heq]
    exact isClosed_iInter fun k ↦ isClosed_iInter fun _ ↦
      isClosed_eq (lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 2 k).continuous continuous_const
  refine isZSet_iff.mpr ⟨hclosed, fun ε hε ↦ ?_⟩
  obtain ⟨g, hg_cont, hg_close, hg_ne⟩ := exists_avoid_zero_ell2Space hε
  let f : ell2Space → ell2Space :=
    fun x ↦ x + tailLiftLI N (g (tailDropCLM N x) - tailDropCLM N x)
  have hf_cont : Continuous f := continuous_id.add
    ((tailLiftLI N).continuous.comp
      ((hg_cont.comp (tailDropCLM N).continuous).sub (tailDropCLM N).continuous))
  refine ⟨f, hf_cont, fun x ↦ ?_, ?_⟩
  · rw [dist_eq_norm]
    dsimp only [f]
    rw [add_sub_cancel_left, (tailLiftLI N).norm_map]
    exact hg_close (tailDropCLM N x)
  · rw [Set.disjoint_left]
    rintro _ ⟨x, rfl⟩ hmem
    have hdrop : tailDropCLM N (f x) = g (tailDropCLM N x) := by
      dsimp only [f]
      rw [map_add, tailDropCLM_tailLiftLI, add_sub_cancel]
    have hdrop0 : tailDropCLM N (f x) = 0 := by
      ext k
      rw [tailDropCLM_apply]
      exact hmem (k + N) (Nat.le_add_left N k)
    exact hg_ne (tailDropCLM N x) (hdrop.symm.trans hdrop0)

/-- **Compact subsets of $\ell_2$ are $Z$-sets**: every compact subset $K \subseteq \ell_2$
is a $Z$-set in $\ell_2$. -/
theorem isZSet_of_isCompact_ell2Space {K : Set ell2Space} (hK : IsCompact K) :
    IsZSet K := by
  refine isZSet_iff.mpr ⟨hK.isClosed, fun ε hε ↦ ?_⟩
  set η : ℝ := ε / 4
  have hη_pos : 0 < η := by positivity
  have hη_lt : η < ε / 2 := by dsimp [η]; linarith
  obtain ⟨S, _, hK_cov⟩ :=
    hK.elim_nhds_subcover (fun x ↦ Metric.ball x (η / 2))
      (fun x _ ↦ Metric.ball_mem_nhds x (by positivity))
  have hN_each : ∀ p ∈ S, ∃ N : ℕ, ‖tailDropCLM N p‖ < η / 2 := fun p _ ↦ by
    have ht := (tendsto_norm_tailDropCLM p).eventually (Iio_mem_nhds (by positivity : 0 < η / 2))
    obtain ⟨N, hN⟩ := eventually_atTop.mp ht
    exact ⟨N, hN N le_rfl⟩
  choose Nmap hNmap using hN_each
  let N : ℕ := S.attach.sup fun p ↦ Nmap p.1 p.2
  have htail_K : ∀ y ∈ K, ‖tailDropCLM N y‖ < η := fun y hy ↦ by
    have hy' := hK_cov hy
    simp only [mem_iUnion, exists_prop] at hy'
    obtain ⟨p, hpS, hyp⟩ := hy'
    have hN_ge : Nmap p hpS ≤ N :=
      Finset.le_sup (f := fun q : {q // q ∈ S} ↦ Nmap q.1 q.2)
        (Finset.mem_attach _ ⟨p, hpS⟩)
    have hmono : ‖tailDropCLM N p‖ ≤ ‖tailDropCLM (Nmap p hpS) p‖ := by
      have htsum : (∑' k : ℕ, ‖p (k + N)‖ ^ 2) ≤ ∑' k : ℕ, ‖p (k + Nmap p hpS)‖ ^ 2 := by
        obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hN_ge
        have hdrop := tsum_sq_tailDrop_le d (tailDropCLM (Nmap p hpS) p)
        refine le_trans (le_of_eq (tsum_congr fun k ↦ ?_)) hdrop
        rw [hd, tailDropCLM_apply, add_assoc, add_comm d (Nmap p hpS)]
      rw [norm_lp_eq_sqrt_tsum, norm_lp_eq_sqrt_tsum]
      exact Real.sqrt_le_sqrt htsum
    have hdiff : ‖tailDropCLM N y - tailDropCLM N p‖ < η / 2 := by
      rw [← map_sub]
      exact (norm_tailDropCLM_le N (y - p)).trans_lt (by simpa [mem_ball, dist_eq_norm] using hyp)
    calc ‖tailDropCLM N y‖ = ‖(tailDropCLM N y - tailDropCLM N p) + tailDropCLM N p‖ := by
          congr 1; abel
      _ ≤ ‖tailDropCLM N y - tailDropCLM N p‖ + ‖tailDropCLM N p‖ := norm_add_le _ _
      _ < η / 2 + η / 2 := add_lt_add hdiff (hmono.trans_lt (hNmap p hpS))
      _ = η := by ring
  obtain ⟨h, hh_cont, hh_close, hh_ge⟩ := exists_avoid_ball_ell2Space hε hη_pos hη_lt
  let f : ell2Space → ell2Space :=
    fun x ↦ x + tailLiftLI N (h (tailDropCLM N x) - tailDropCLM N x)
  have hf_cont : Continuous f := continuous_id.add
    ((tailLiftLI N).continuous.comp
      ((hh_cont.comp (tailDropCLM N).continuous).sub (tailDropCLM N).continuous))
  refine ⟨f, hf_cont, fun x ↦ ?_, ?_⟩
  · rw [dist_eq_norm]
    dsimp only [f]
    rw [add_sub_cancel_left, (tailLiftLI N).norm_map]
    exact hh_close (tailDropCLM N x)
  · rw [Set.disjoint_left]
    rintro _ ⟨x, rfl⟩ hmem
    have hdrop : tailDropCLM N (f x) = h (tailDropCLM N x) := by
      dsimp only [f]
      rw [map_add, tailDropCLM_tailLiftLI, add_sub_cancel]
    have hge := hh_ge (tailDropCLM N x)
    have hlt := htail_K (f x) hmem
    rw [hdrop] at hlt
    linarith

/-- **$\sigma$-compact subsets of $\ell_2$ are $\sigma$-$Z$-sets**. -/
theorem isSigmaZSet_of_isSigmaCompact_ell2Space {S : Set ell2Space} (hS : IsSigmaCompact S) :
    IsSigmaZSet S := by
  obtain ⟨K, hKcomp, rfl⟩ := hS
  exact ⟨K, fun n ↦ isZSet_of_isCompact_ell2Space (hKcomp n), rfl⟩

/-- The finite-support subspace $\ell_2^f$ is a $\sigma$-$Z$-set in $\ell_2$. -/
theorem isSigmaZSet_finiteSupportL2 :
    IsSigmaZSet (TauCeti.finiteSupportL2 ℝ : Set ell2Space) :=
  isSigmaZSet_of_isSigmaCompact_ell2Space isSigmaCompact_finiteSupportL2

/-- The Curtis–Dobrowolski–Mogilski model set $\ell_2^f \times Q$ is a $\sigma$-$Z$-set in
$\ell_2 \times Q$. -/
theorem isSigmaZSet_finiteSupportL2_prod_hilbertCube :
    IsSigmaZSet ((TauCeti.finiteSupportL2 ℝ : Set ell2Space) ×ˢ (Set.univ : Set HilbertCube)) :=
  isSigmaZSet_finiteSupportL2.prod_left

/-- Every end-face $\{z \in Q \mid z_n = 0\}$ of the Hilbert cube is a $Z$-set. -/
theorem isZSet_hilbertCube_face_zero (n : ℕ) :
    IsZSet {z : HilbertCube | (z n : ℝ) = 0} := by
  have hclosed : IsClosed {z : HilbertCube | (z n : ℝ) = 0} :=
    isClosed_eq (continuous_subtype_val.comp (continuous_apply n)) continuous_const
  refine isZSet_iff.mpr ⟨hclosed, fun ε hε ↦ ?_⟩
  set δ : ℝ := min (1 / 2) (ε / 2)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ_le : δ ≤ 1 / 2 := min_le_left _ _
  let f : HilbertCube → HilbertCube := fun z m ↦
    if m = n then ⟨max δ (z m : ℝ), le_max_of_le_left hδ_pos.le,
      max_le (by linarith) (z m).2.2⟩
    else z m
  have hf_cont : Continuous f := continuous_pi fun m ↦ by
    dsimp only [f]
    split_ifs
    · exact Continuous.subtype_mk
        (continuous_const.max (continuous_subtype_val.comp (continuous_apply m))) _
    · exact continuous_apply m
  refine ⟨f, hf_cont, fun z ↦ ?_, ?_⟩
  · have hdist : dist (f z) z ≤ δ := by
      rw [PiCountable.dist_eq_tsum]
      have hterm : (fun m : ℕ ↦ min ((2 : ℝ)⁻¹ ^ Encodable.encode m) (dist (f z m) (z m))) =
          fun m : ℕ ↦ if m = n then min ((2 : ℝ)⁻¹ ^ Encodable.encode n) (dist (f z n) (z n))
            else 0 := by
        funext m
        split_ifs with hmn
        · subst hmn; rfl
        · have hfz : f z m = z m := by simp [f, hmn]
          rw [hfz, dist_self, min_eq_right (by positivity)]
      rw [hterm, tsum_ite_eq]
      refine (min_le_right _ _).trans ?_
      have hfz : (f z n : ℝ) = max δ (z n : ℝ) := by simp [f]
      rw [Subtype.dist_eq, Real.dist_eq, hfz,
        abs_of_nonneg (sub_nonneg.mpr (le_max_right _ _))]
      rcases le_total δ (z n : ℝ) with hle | hle
      · rw [max_eq_right hle, sub_self]; exact hδ_pos.le
      · rw [max_eq_left hle]; linarith [(z n).2.1]
    exact hdist.trans_lt (lt_of_le_of_lt (min_le_right _ _) (by linarith))
  · rw [Set.disjoint_left]
    rintro _ ⟨z, rfl⟩ hz
    have hval : (f z n : ℝ) = max δ (z n : ℝ) := by simp [f]
    have h0 : (f z n : ℝ) = 0 := hz
    have hge : δ ≤ (f z n : ℝ) := by rw [hval]; exact le_max_left _ _
    linarith

/-- Every end-face $\{z \in Q \mid z_n = 1\}$ of the Hilbert cube is a $Z$-set. -/
theorem isZSet_hilbertCube_face_one (n : ℕ) :
    IsZSet {z : HilbertCube | (z n : ℝ) = 1} := by
  have hclosed : IsClosed {z : HilbertCube | (z n : ℝ) = 1} :=
    isClosed_eq (continuous_subtype_val.comp (continuous_apply n)) continuous_const
  refine isZSet_iff.mpr ⟨hclosed, fun ε hε ↦ ?_⟩
  set δ : ℝ := min (1 / 2) (ε / 2)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ_le : δ ≤ 1 / 2 := min_le_left _ _
  let f : HilbertCube → HilbertCube := fun z m ↦
    if m = n then ⟨min (1 - δ) (z m : ℝ), le_min (by linarith) (z m).2.1,
      min_le_of_left_le (by linarith)⟩
    else z m
  have hf_cont : Continuous f := continuous_pi fun m ↦ by
    dsimp only [f]
    split_ifs
    · exact Continuous.subtype_mk
        (continuous_const.min (continuous_subtype_val.comp (continuous_apply m))) _
    · exact continuous_apply m
  refine ⟨f, hf_cont, fun z ↦ ?_, ?_⟩
  · have hdist : dist (f z) z ≤ δ := by
      rw [PiCountable.dist_eq_tsum]
      have hterm : (fun m : ℕ ↦ min ((2 : ℝ)⁻¹ ^ Encodable.encode m) (dist (f z m) (z m))) =
          fun m : ℕ ↦ if m = n then min ((2 : ℝ)⁻¹ ^ Encodable.encode n) (dist (f z n) (z n))
            else 0 := by
        funext m
        split_ifs with hmn
        · subst hmn; rfl
        · have hfz : f z m = z m := by simp [f, hmn]
          rw [hfz, dist_self, min_eq_right (by positivity)]
      rw [hterm, tsum_ite_eq]
      refine (min_le_right _ _).trans ?_
      have hfz : (f z n : ℝ) = min (1 - δ) (z n : ℝ) := by simp [f]
      rw [Subtype.dist_eq, Real.dist_eq, hfz,
        abs_of_nonpos (sub_nonpos.mpr (min_le_right _ _)), neg_sub]
      rcases le_total (1 - δ) (z n : ℝ) with hle | hle
      · rw [min_eq_left hle]; linarith [(z n).2.2]
      · rw [min_eq_right hle, sub_self]; exact hδ_pos.le
    exact hdist.trans_lt (lt_of_le_of_lt (min_le_right _ _) (by linarith))
  · rw [Set.disjoint_left]
    rintro _ ⟨z, rfl⟩ hz
    have hval : (f z n : ℝ) = min (1 - δ) (z n : ℝ) := by simp [f]
    have h1 : (f z n : ℝ) = 1 := hz
    have hle : (f z n : ℝ) ≤ 1 - δ := by rw [hval]; exact min_le_left _ _
    linarith

/-- The pseudo-boundary $B(Q) = Q \setminus s$ of the Hilbert cube is a $\sigma$-$Z$-set in
$Q$. -/
theorem isSigmaZSet_hilbertCubePseudoBoundary :
    IsSigmaZSet hilbertCubePseudoBoundary := by
  have heq : hilbertCubePseudoBoundary =
      (⋃ n : ℕ, {z : HilbertCube | (z n : ℝ) = 0}) ∪
        (⋃ n : ℕ, {z : HilbertCube | (z n : ℝ) = 1}) := by
    ext z
    simp only [mem_hilbertCubePseudoBoundary_iff_exists, mem_union, mem_iUnion, mem_ofPred_eq]
    constructor
    · rintro ⟨n, h0 | h1⟩
      · exact Or.inl ⟨n, h0⟩
      · exact Or.inr ⟨n, h1⟩
    · rintro (⟨n, h0⟩ | ⟨n, h1⟩)
      · exact ⟨n, Or.inl h0⟩
      · exact ⟨n, Or.inr h1⟩
  rw [heq]
  exact IsSigmaZSet.union
    ⟨fun n ↦ {z : HilbertCube | (z n : ℝ) = 0}, isZSet_hilbertCube_face_zero, rfl⟩
    ⟨fun n ↦ {z : HilbertCube | (z n : ℝ) = 1}, isZSet_hilbertCube_face_one, rfl⟩

end Ell2AndHilbertCubeZSets

/-! ### 4. Sharpness witnesses -/

section SharpnessWitnesses

/-- Sharpness contrast between $\ell_2$ and $\mathbb{R}$: no singleton $\{x_0\} \subseteq
\mathbb{R}$ is a $Z$-set in $\mathbb{R}$ (by the intermediate value theorem). -/
theorem not_isZSet_singleton_real (x₀ : ℝ) : ¬ IsZSet ({x₀} : Set ℝ) := by
  intro hZ
  obtain ⟨f, hf_cont, hf_close, hf_disj⟩ := hZ.exists_approx zero_lt_one
  have hlow : f (x₀ - 2) < x₀ := by
    have h := hf_close (x₀ - 2)
    rw [Real.dist_eq, abs_lt] at h
    linarith
  have hhigh : x₀ < f (x₀ + 2) := by
    have h := hf_close (x₀ + 2)
    rw [Real.dist_eq, abs_lt] at h
    linarith
  obtain ⟨t, _, ht⟩ := intermediate_value_Icc (show x₀ - 2 ≤ x₀ + 2 by linarith)
    hf_cont.continuousOn ⟨hlow.le, hhigh.le⟩
  exact Set.disjoint_left.mp hf_disj ⟨t, ht⟩ rfl

/-- `Set.univ` is not a $\sigma$-$Z$-set in $\ell_2$ (by the Baire category theorem). -/
theorem not_isSigmaZSet_univ_ell2Space : ¬ IsSigmaZSet (Set.univ : Set ell2Space) :=
  fun h ↦ h.ne_univ rfl

end SharpnessWitnesses

end PaperLib.SymplecticFloer.ClarkeContactTorunczykCore
