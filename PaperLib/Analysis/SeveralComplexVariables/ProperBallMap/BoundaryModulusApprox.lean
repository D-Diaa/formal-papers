/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SeveralComplexVariables.ProperBallMap.InvariantPeak

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Complex.UniformLimit

/-!
# One-Step Invariant Boundary-Modulus Approximation on the Complex Unit Ball

Building on the orbit pseudometric, colored spherical nets, orthogonal linear isometries, and
`G₀`-invariant vector-valued peak polynomials from
`PaperLib.Analysis.SeveralComplexVariables.ProperBallMap.InvariantPeak`, this module proves the
inductive modification step underlying the Løw–Lichtblau invariant continuous boundary-modulus
theorem:

1. **Orthogonal `K`-block Euclidean coordinates** (`PaperLib.ProperBallMap.euclideanBlockProj`,
   `PaperLib.ProperBallMap.euclideanBlockAssemble`): block projections and direct-sum assembly
   between `Fin K → EuclideanSpace ℂ (Fin d)` and `EuclideanSpace ℂ (Fin (K * d))` preserving
   `L²` inner products, squared norms, and holomorphicity.
2. **One-step invariant boundary-modulus modification**
   (`PaperLib.ProperBallMap.exists_invariant_boundaryModulus_step`): for `1 ≤ n` and any finite
   subgroup `G₀ ≤ Matrix.unitaryGroup (Fin n) ℂ`, there exist a fixed target dimension `M ≥ 1` and
   a fixed contraction parameter `θ ∈ (0, 1)` such that whenever
   `f : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin M)` is entire and `G₀`-invariant with
   `‖f ζ‖ < φ ζ` and `φ ζ ^ 2 - ‖f ζ‖ ^ 2 ≤ μ` on `Metric.sphere 0 1` (`0 < μ`), one can add an
   entire `G₀`-invariant map `g` bounded by `(1 / 4) * √μ` on `Metric.closedBall 0 1` so that
   `‖f ζ + g ζ‖ < φ ζ` and `φ ζ ^ 2 - ‖f ζ + g ζ‖ ^ 2 ≤ (1 - θ) * μ` everywhere on
   `Metric.sphere 0 1`.

## Main definitions

* `PaperLib.ProperBallMap.euclideanBlockProj`, `PaperLib.ProperBallMap.euclideanBlockAssemble`:
  orthogonal `K`-block coordinates on `EuclideanSpace ℂ (Fin (K * d))`.

## Main results

* `PaperLib.ProperBallMap.norm_sq_euclideanBlockAssemble`,
  `PaperLib.ProperBallMap.inner_eq_sum_euclideanBlockProj`,
  `PaperLib.ProperBallMap.differentiable_euclideanBlockAssemble`: Pythagorean norm, inner-product
  decomposition, and holomorphicity of block assembly.
* `PaperLib.ProperBallMap.exists_invariant_boundaryModulus_step`: uniform geometric reduction of
  the squared boundary-modulus deficit by an entire `G₀`-invariant map of controlled closed-ball
  norm.
-/

public section

open Metric Set
open scoped Matrix

namespace PaperLib.ProperBallMap

/-! ### 1. Orthogonal `K`-block coordinates on `EuclideanSpace ℂ (Fin (K * d))` -/

section BlockCoordinates

/-- Projection onto the `c`-th block of `EuclideanSpace ℂ (Fin (K * d))` under `finProdFinEquiv`. -/
noncomputable def euclideanBlockProj {K d : ℕ} (c : Fin K)
    (v : EuclideanSpace ℂ (Fin (K * d))) : EuclideanSpace ℂ (Fin d) :=
  WithLp.toLp 2 fun j : Fin d ↦ v (finProdFinEquiv (c, j))

theorem euclideanBlockProj_def {K d : ℕ} (c : Fin K) (v : EuclideanSpace ℂ (Fin (K * d)))
    (j : Fin d) :
    euclideanBlockProj c v j = v (finProdFinEquiv (c, j)) := by
  rfl

/-- Orthogonal `L²` assembly of `K` vectors in `EuclideanSpace ℂ (Fin d)` into
`EuclideanSpace ℂ (Fin (K * d))`. -/
noncomputable def euclideanBlockAssemble {K d : ℕ}
    (blocks : Fin K → EuclideanSpace ℂ (Fin d)) : EuclideanSpace ℂ (Fin (K * d)) :=
  WithLp.toLp 2 fun idx : Fin (K * d) ↦
    blocks (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2

theorem euclideanBlockAssemble_def {K d : ℕ} (blocks : Fin K → EuclideanSpace ℂ (Fin d))
    (idx : Fin (K * d)) :
    euclideanBlockAssemble blocks idx =
      blocks (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2 := by
  rfl

/-- Projecting the `c`-th block of `euclideanBlockAssemble blocks` recovers `blocks c`. -/
@[simp]
theorem euclideanBlockProj_assemble {K d : ℕ} (c : Fin K)
    (blocks : Fin K → EuclideanSpace ℂ (Fin d)) :
    euclideanBlockProj c (euclideanBlockAssemble blocks) = blocks c := by
  ext j
  change blocks (finProdFinEquiv.symm (finProdFinEquiv (c, j))).1
      (finProdFinEquiv.symm (finProdFinEquiv (c, j))).2 = blocks c j
  rw [Equiv.symm_apply_apply]

/-- Assembling all block projections of `v` recovers `v`. -/
@[simp]
theorem euclideanBlockAssemble_proj {K d : ℕ} (v : EuclideanSpace ℂ (Fin (K * d))) :
    euclideanBlockAssemble (fun c ↦ euclideanBlockProj c v) = v := by
  ext idx
  change v (finProdFinEquiv (finProdFinEquiv.symm idx)) = v idx
  rw [Equiv.apply_symm_apply]

private lemma euclideanBlockProj_add {K d : ℕ} (c : Fin K)
    (u v : EuclideanSpace ℂ (Fin (K * d))) :
    euclideanBlockProj c (u + v) = euclideanBlockProj c u + euclideanBlockProj c v := by
  ext j
  rfl

private lemma euclideanBlockProj_sub {K d : ℕ} (c : Fin K)
    (u v : EuclideanSpace ℂ (Fin (K * d))) :
    euclideanBlockProj c (u - v) = euclideanBlockProj c u - euclideanBlockProj c v := by
  ext j
  rfl

private lemma euclideanBlockAssemble_add {K d : ℕ}
    (b₁ b₂ : Fin K → EuclideanSpace ℂ (Fin d)) :
    euclideanBlockAssemble (fun c ↦ b₁ c + b₂ c) =
      euclideanBlockAssemble b₁ + euclideanBlockAssemble b₂ := by
  ext idx
  rfl

/-- Pythagorean squared-norm identity for `euclideanBlockAssemble`. -/
theorem norm_sq_euclideanBlockAssemble {K d : ℕ}
    (blocks : Fin K → EuclideanSpace ℂ (Fin d)) :
    ‖euclideanBlockAssemble blocks‖ ^ 2 = ∑ c : Fin K, ‖blocks c‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [EuclideanSpace.norm_sq_eq (blocks c)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  change ‖blocks (finProdFinEquiv.symm (finProdFinEquiv (c, j))).1
      (finProdFinEquiv.symm (finProdFinEquiv (c, j))).2‖ ^ 2 = ‖blocks c j‖ ^ 2
  rw [Equiv.symm_apply_apply]

private lemma norm_le_norm_euclideanBlockAssemble {K d : ℕ}
    (blocks : Fin K → EuclideanSpace ℂ (Fin d)) (c : Fin K) :
    ‖blocks c‖ ≤ ‖euclideanBlockAssemble blocks‖ := by
  have hsq : ‖blocks c‖ ^ 2 ≤ ‖euclideanBlockAssemble blocks‖ ^ 2 := by
    rw [norm_sq_euclideanBlockAssemble]
    exact Finset.single_le_sum (fun c' _ ↦ sq_nonneg ‖blocks c'‖) (Finset.mem_univ c)
  nlinarith [norm_nonneg (blocks c), norm_nonneg (euclideanBlockAssemble blocks)]

private lemma norm_euclideanBlockProj_le {K d : ℕ} (c : Fin K)
    (v : EuclideanSpace ℂ (Fin (K * d))) :
    ‖euclideanBlockProj c v‖ ≤ ‖v‖ := by
  simpa only [euclideanBlockAssemble_proj] using
    norm_le_norm_euclideanBlockAssemble (fun c' ↦ euclideanBlockProj c' v) c

private lemma norm_euclideanBlockAssemble_le_sum {K d : ℕ}
    (blocks : Fin K → EuclideanSpace ℂ (Fin d)) :
    ‖euclideanBlockAssemble blocks‖ ≤ ∑ c : Fin K, ‖blocks c‖ := by
  have hsum_nn : 0 ≤ ∑ c : Fin K, ‖blocks c‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hsq : ‖euclideanBlockAssemble blocks‖ ^ 2 ≤ (∑ c : Fin K, ‖blocks c‖) ^ 2 := by
    rw [norm_sq_euclideanBlockAssemble]
    calc
      ∑ c : Fin K, ‖blocks c‖ ^ 2
        ≤ ∑ c : Fin K, ‖blocks c‖ * (∑ c' : Fin K, ‖blocks c'‖) := by
          refine Finset.sum_le_sum fun c _ ↦ ?_
          rw [sq]
          exact mul_le_mul_of_nonneg_left
            (Finset.single_le_sum (fun c' _ ↦ norm_nonneg (blocks c')) (Finset.mem_univ c))
            (norm_nonneg (blocks c))
      _ = (∑ c : Fin K, ‖blocks c‖) ^ 2 := by rw [← Finset.sum_mul, sq]
  nlinarith [norm_nonneg (euclideanBlockAssemble blocks)]

/-- Inner-product decomposition across orthogonal blocks on `EuclideanSpace ℂ (Fin (K * d))`. -/
theorem inner_eq_sum_euclideanBlockProj {K d : ℕ}
    (u v : EuclideanSpace ℂ (Fin (K * d))) :
    inner ℂ u v = ∑ c : Fin K, inner ℂ (euclideanBlockProj c u) (euclideanBlockProj c v) := by
  simp only [PiLp.inner_apply]
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  rfl

/-- Complex differentiability of `z ↦ euclideanBlockAssemble (fun c ↦ blocks c z)` from blockwise
differentiability. -/
theorem differentiable_euclideanBlockAssemble {n K d : ℕ}
    {blocks : Fin K → EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin d)}
    (h : ∀ c : Fin K, Differentiable ℂ (blocks c)) :
    Differentiable ℂ (fun z ↦ euclideanBlockAssemble (fun c ↦ blocks c z)) := by
  refine (differentiable_piLp 2).mpr fun idx ↦ ?_
  exact (differentiable_piLp 2).mp (h (finProdFinEquiv.symm idx).1) (finProdFinEquiv.symm idx).2

end BlockCoordinates

/-! ### 2. Shell tail and distance-weighted peak sums -/

section ShellSums

private lemma sum_fiberwise_eq {α β γ : Type*} [DecidableEq β] [AddCommMonoid γ]
    (S : Finset α) (T : Finset β) (g : α → β) (f : α → γ) (hg : ∀ a ∈ S, g a ∈ T) :
    ∑ a ∈ S, f a = ∑ b ∈ T, ∑ a ∈ S with g a = b, f a := by
  classical
  have hS : S = T.biUnion (fun b ↦ S.filter (fun x ↦ g x = b)) := by
    ext a
    simp only [Finset.mem_biUnion, Finset.mem_filter]
    exact ⟨fun ha ↦ ⟨g a, hg a ha, ha, rfl⟩, fun ⟨_, _, ha, _⟩ ↦ ha⟩
  conv_lhs => rw [hS]
  refine Finset.sum_biUnion fun b₁ _ b₂ _ hne ↦ Finset.disjoint_left.mpr fun a ha₁ ha₂ ↦ ?_
  exact hne ((Finset.mem_filter.mp ha₁).2.symm.trans (Finset.mem_filter.mp ha₂).2)

private lemma sum_Icc_inv_sq_telescope {Λ : ℕ} (hΛ : 2 ≤ Λ) :
    ∀ M : ℕ, ∑ j ∈ Finset.Icc Λ M, (1 / (j : ℝ) ^ 2) ≤
      1 / ((Λ - 1 : ℕ) : ℝ) - if Λ ≤ M then 1 / (M : ℝ) else 1 / ((Λ - 1 : ℕ) : ℝ) := by
  intro M
  induction M with
  | zero =>
    have hnot : ¬ Λ ≤ 0 := by omega
    have hemp : Finset.Icc Λ 0 = ∅ := Finset.Icc_eq_empty hnot
    simp [hemp, hnot]
  | succ M ih =>
    by_cases hlt : M + 1 < Λ
    · have hnot : ¬ Λ ≤ M + 1 := by omega
      have hemp : Finset.Icc Λ (M + 1) = ∅ := Finset.Icc_eq_empty hnot
      simp [hemp, hnot]
    · push Not at hlt
      have hins : Finset.Icc Λ (M + 1) = insert (M + 1) (Finset.Icc Λ M) := by
        ext j
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnotMem : M + 1 ∉ Finset.Icc Λ M := by
        simp only [Finset.mem_Icc]
        omega
      rw [hins, Finset.sum_insert hnotMem]
      simp only [hlt, ↓reduceIte]
      rcases eq_or_lt_of_le hlt with heq | hgt
      · have hnotM : ¬ Λ ≤ M := by omega
        have hempM : Finset.Icc Λ M = ∅ := Finset.Icc_eq_empty hnotM
        rw [hempM, Finset.sum_empty, add_zero]
        have hM_eq : Λ - 1 = M := by omega
        rw [hM_eq]
        have hM_pos : (0 : ℝ) < (M : ℝ) := by
          have : 1 ≤ M := by omega
          exact_mod_cast this
        have hM1_pos : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := by positivity
        have hdiff : 1 / (M : ℝ) - 1 / ((M + 1 : ℕ) : ℝ) =
            1 / ((M : ℝ) * ((M + 1 : ℕ) : ℝ)) := by
          field_simp [hM_pos.ne', hM1_pos.ne']
          push_cast
          ring
        rw [hdiff]
        exact one_div_le_one_div_of_le (mul_pos hM_pos hM1_pos) (by
          push_cast
          nlinarith)
      · have hleM : Λ ≤ M := by omega
        simp only [hleM, ↓reduceIte] at ih
        have hM_pos : (0 : ℝ) < (M : ℝ) := by
          have : 1 ≤ M := by omega
          exact_mod_cast this
        have hM1_pos : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := by positivity
        have hstep : 1 / ((M + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / (M : ℝ) - 1 / ((M + 1 : ℕ) : ℝ) := by
          have hdiff : 1 / (M : ℝ) - 1 / ((M + 1 : ℕ) : ℝ) =
              1 / ((M : ℝ) * ((M + 1 : ℕ) : ℝ)) := by
            field_simp [hM_pos.ne', hM1_pos.ne']
            push_cast
            ring
          rw [hdiff]
          exact one_div_le_one_div_of_le (mul_pos hM_pos hM1_pos) (by
            push_cast
            nlinarith)
        linarith

private lemma sum_Icc_inv_sq_le {Λ M : ℕ} (hΛ : 2 ≤ Λ) :
    ∑ j ∈ Finset.Icc Λ M, (1 / (j : ℝ) ^ 2) ≤ 2 / (Λ : ℝ) := by
  have htel := sum_Icc_inv_sq_telescope hΛ M
  have hsub_nn : 0 ≤ (if Λ ≤ M then 1 / (M : ℝ) else 1 / ((Λ - 1 : ℕ) : ℝ)) := by
    split_ifs <;> positivity
  have hΛ1_pos : (0 : ℝ) < ((Λ - 1 : ℕ) : ℝ) := by
    have : 1 ≤ Λ - 1 := by omega
    exact_mod_cast this
  have hΛ_pos : (0 : ℝ) < (Λ : ℝ) := by
    have : 1 ≤ Λ := by omega
    exact_mod_cast this
  have h1 : ∑ j ∈ Finset.Icc Λ M, (1 / (j : ℝ) ^ 2) ≤ 1 / ((Λ - 1 : ℕ) : ℝ) := by linarith
  refine h1.trans ?_
  rw [div_le_div_iff₀ hΛ1_pos hΛ_pos]
  have h2 : Λ ≤ 2 * (Λ - 1) := by omega
  have h2' : (Λ : ℝ) ≤ ((2 * (Λ - 1) : ℕ) : ℝ) := by exact_mod_cast h2
  push_cast at h2'
  linarith

private noncomputable def shellTailConst (n m : ℕ) : ℝ :=
  ((9 * (n : ℝ)) ^ (2 * n)) * ((2 : ℝ) ^ m) * ((32 * ((2 * n + 2 : ℕ) : ℝ)) ^ (2 * n + 2))

private lemma shellTailConst_pos {n : ℕ} (hn : 1 ≤ n) (m : ℕ) : 0 < shellTailConst n m := by
  have _hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  dsimp [shellTailConst]
  positivity

private lemma sum_far_unitaryOrbitPeakMap_le {n : ℕ} (hn : 1 ≤ n)
    {G₀ : Subgroup (Matrix.unitaryGroup (Fin n) ℂ)}
    {F : Finset (Matrix.unitaryGroup (Fin n) ℂ)} (hF : F.Nonempty)
    (hFG : ∀ U, U ∈ F ↔ U ∈ G₀) {N Λ : ℕ} (hN : 1 ≤ N) (hΛ : 2 ≤ Λ)
    {J S : Finset (EuclideanSpace ℂ (Fin n))}
    (hJ_sp : ∀ ξ ∈ J, ξ ∈ Metric.sphere 0 1)
    (hJ_sep : ∀ ξ₁ ∈ J, ∀ ξ₂ ∈ J, ξ₁ ≠ ξ₂ →
      1 / Real.sqrt (8 * ((2 * n + 2 : ℕ) : ℝ) * (N : ℝ)) ≤ unitaryOrbitDist F hF ξ₁ ξ₂)
    (hSJ : S ⊆ J) {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ Metric.closedBall 0 1)
    (hfar : ∀ ξ ∈ S,
      (Λ : ℝ) * (1 / Real.sqrt (8 * ((2 * n + 2 : ℕ) : ℝ) * (N : ℝ))) ≤
        unitaryOrbitDist F hF z ξ) :
    ∑ ξ ∈ S, ‖unitaryOrbitPeakMap F ξ (2 * (2 * n + 2) * N) z‖ ≤
      2 * shellTailConst n F.card / (Λ : ℝ) := by
  classical
  let p : ℕ := 2 * n + 2
  have hp : 1 ≤ p := by dsimp [p]; omega
  have _hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have _hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  let r : ℝ := 1 / Real.sqrt (8 * (p : ℝ) * (N : ℝ))
  have hr_pos : 0 < r := by positivity
  have h1F : (1 : Matrix.unitaryGroup (Fin n) ℂ) ∈ F := (hFG _).mpr G₀.one_mem
  have htc_pos : 0 < shellTailConst n F.card := shellTailConst_pos hn F.card
  let Kmax : ℕ := Nat.floor (2 / r)
  let shellOf : EuclideanSpace ℂ (Fin n) → ℕ := fun ξ ↦
    Nat.floor (unitaryOrbitDist F hF z ξ / r)
  have hmaps : ∀ ξ ∈ S, shellOf ξ ∈ Finset.Icc Λ Kmax := fun ξ hξ ↦ by
    rw [Finset.mem_Icc]
    have hξ_sp : ξ ∈ Metric.sphere 0 1 := hJ_sp ξ (hSJ hξ)
    have hle2 : unitaryOrbitDist F hF z ξ ≤ 2 :=
      unitaryOrbitDist_le_two hF h1F hz (sphere_subset_closedBall hξ_sp)
    have hgeΛ : (Λ : ℝ) ≤ unitaryOrbitDist F hF z ξ / r :=
      (le_div_iff₀ hr_pos).mpr (hfar ξ hξ)
    exact ⟨Nat.le_floor hgeΛ, Nat.floor_mono (div_le_div_of_nonneg_right hle2 hr_pos.le)⟩
  rw [sum_fiberwise_eq S (Finset.Icc Λ Kmax) shellOf _ hmaps]
  have hfib_le : ∀ j ∈ Finset.Icc Λ Kmax,
      (∑ ξ ∈ S with shellOf ξ = j,
        ‖unitaryOrbitPeakMap F ξ (2 * p * N) z‖) ≤
          shellTailConst n F.card * (1 / (j : ℝ) ^ 2) := by
    intro j hj
    have hj_geΛ : Λ ≤ j := (Finset.mem_Icc.mp hj).1
    have hj1 : 1 ≤ j := by omega
    have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj1
    let Fib : Finset (EuclideanSpace ℂ (Fin n)) := S.filter (fun x ↦ shellOf x = j)
    have hFibJ : Fib ⊆ J := (Finset.filter_subset _ S).trans hSJ
    have hFib_ball : ∀ ξ ∈ Fib, unitaryOrbitDist F hF z ξ ≤ ((2 * j : ℕ) : ℝ) * r := by
      intro ξ hξ
      have hfl : shellOf ξ = j := (Finset.mem_filter.mp hξ).2
      have hlt1 : unitaryOrbitDist F hF z ξ / r < (j : ℝ) + 1 := by
        simpa [shellOf, hfl] using Nat.lt_floor_add_one (unitaryOrbitDist F hF z ξ / r)
      have hj_le2j : (j : ℝ) + 1 ≤ ((2 * j : ℕ) : ℝ) := by
        push_cast
        have : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
        linarith
      exact (div_le_iff₀ hr_pos).mp (hlt1.le.trans hj_le2j)
    have hcard := card_orbitBall_le hn hF hFG hr_pos (2 * j) hJ_sep z hFibJ hFib_ball
    have hcard_le : Fib.card ≤ (9 * n * j) ^ (2 * n) :=
      hcard.trans (Nat.pow_le_pow_left (by nlinarith) (2 * n))
    have hcard_real : (Fib.card : ℝ) ≤ ((9 * (n : ℝ)) ^ (2 * n)) * (j : ℝ) ^ (2 * n) := by
      have hc : (Fib.card : ℝ) ≤ (((9 * n * j) ^ (2 * n) : ℕ) : ℝ) := by exact_mod_cast hcard_le
      refine hc.trans (le_of_eq ?_)
      push_cast
      ring
    have hterm_le : ∀ ξ ∈ Fib,
        ‖unitaryOrbitPeakMap F ξ (2 * p * N) z‖ ≤
          (2 : ℝ) ^ F.card * (32 * (p : ℝ)) ^ p / (j : ℝ) ^ (2 * p) := by
      intro ξ hξ
      have hfl : shellOf ξ = j := (Finset.mem_filter.mp hξ).2
      have hge_div : (j : ℝ) ≤ unitaryOrbitDist F hF z ξ / r := by
        rw [← hfl]
        exact Nat.floor_le (div_nonneg (unitaryOrbitDist_nonneg hF z ξ) hr_pos.le)
      have hge_dist : (j : ℝ) / Real.sqrt (8 * (p : ℝ) * (N : ℝ)) ≤ unitaryOrbitDist F hF z ξ := by
        have hmul := (le_div_iff₀ hr_pos).mp hge_div
        simpa [r, div_eq_mul_inv] using hmul
      have hpk := norm_unitaryOrbitPeakMap_le_of_le_orbitDist hF (hJ_sp ξ (hFibJ hξ)) hz
        hp hN hj1 hge_dist
      refine hpk.trans (le_of_eq ?_)
      rw [div_pow, ← pow_mul]
      ring
    have hpow_ge : (j : ℝ) ^ (2 * n + 2) ≤ (j : ℝ) ^ (2 * p) := by
      have hj_ge1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
      exact pow_le_pow_right₀ hj_ge1 (by dsimp [p]; omega)
    have hdiv_eq : (j : ℝ) ^ (2 * n) / (j : ℝ) ^ (2 * n + 2) = 1 / (j : ℝ) ^ 2 := by
      rw [pow_add]
      field_simp [hj_pos.ne']
    calc
      (∑ ξ ∈ Fib, ‖unitaryOrbitPeakMap F ξ (2 * p * N) z‖)
        ≤ ∑ _ξ ∈ Fib, ((2 : ℝ) ^ F.card * (32 * (p : ℝ)) ^ p / (j : ℝ) ^ (2 * p)) :=
          Finset.sum_le_sum hterm_le
      _ = (Fib.card : ℝ) * ((2 : ℝ) ^ F.card * (32 * (p : ℝ)) ^ p / (j : ℝ) ^ (2 * p)) := by
          simp
      _ ≤ (((9 * (n : ℝ)) ^ (2 * n)) * (j : ℝ) ^ (2 * n)) *
            ((2 : ℝ) ^ F.card * (32 * (p : ℝ)) ^ p / (j : ℝ) ^ (2 * p)) :=
          mul_le_mul_of_nonneg_right hcard_real (by positivity)
      _ = shellTailConst n F.card * ((j : ℝ) ^ (2 * n) / (j : ℝ) ^ (2 * p)) := by
          dsimp [shellTailConst, p]
          ring
      _ ≤ shellTailConst n F.card * ((j : ℝ) ^ (2 * n) / (j : ℝ) ^ (2 * n + 2)) := by
          refine mul_le_mul_of_nonneg_left ?_ htc_pos.le
          exact div_le_div_of_nonneg_left (by positivity) (by positivity) hpow_ge
      _ = shellTailConst n F.card * (1 / (j : ℝ) ^ 2) := by rw [hdiv_eq]
  calc
    ∑ j ∈ Finset.Icc Λ Kmax,
        ∑ ξ ∈ S with shellOf ξ = j, ‖unitaryOrbitPeakMap F ξ (2 * p * N) z‖
      ≤ ∑ j ∈ Finset.Icc Λ Kmax, shellTailConst n F.card * (1 / (j : ℝ) ^ 2) :=
        Finset.sum_le_sum hfib_le
    _ = shellTailConst n F.card * ∑ j ∈ Finset.Icc Λ Kmax, (1 / (j : ℝ) ^ 2) := by
        rw [← Finset.mul_sum]
    _ ≤ shellTailConst n F.card * (2 / (Λ : ℝ)) :=
        mul_le_mul_of_nonneg_left (sum_Icc_inv_sq_le hΛ) htc_pos.le
    _ = 2 * shellTailConst n F.card / (Λ : ℝ) := by ring

private noncomputable def crossDistConst (n m : ℕ) : ℝ :=
  (((4 * n + 1 : ℕ) : ℝ) ^ (2 * n)) * ((2 : ℝ) ^ m) + 4 * shellTailConst n m

private lemma crossDistConst_pos {n : ℕ} (hn : 1 ≤ n) (m : ℕ) : 0 < crossDistConst n m := by
  have h1 : 0 < shellTailConst n m := shellTailConst_pos hn m
  dsimp [crossDistConst]
  positivity

private lemma sum_orbitDist_mul_unitaryOrbitPeakMap_le {n : ℕ} (hn : 1 ≤ n)
    {G₀ : Subgroup (Matrix.unitaryGroup (Fin n) ℂ)}
    {F : Finset (Matrix.unitaryGroup (Fin n) ℂ)} (hF : F.Nonempty)
    (hFG : ∀ U, U ∈ F ↔ U ∈ G₀) {N : ℕ} (hN : 1 ≤ N)
    {J S : Finset (EuclideanSpace ℂ (Fin n))}
    (hJ_sp : ∀ ξ ∈ J, ξ ∈ Metric.sphere 0 1)
    (hJ_sep : ∀ ξ₁ ∈ J, ∀ ξ₂ ∈ J, ξ₁ ≠ ξ₂ →
      1 / Real.sqrt (8 * ((2 * n + 2 : ℕ) : ℝ) * (N : ℝ)) ≤ unitaryOrbitDist F hF ξ₁ ξ₂)
    (hSJ : S ⊆ J) {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ Metric.closedBall 0 1) :
    ∑ ξ ∈ S, unitaryOrbitDist F hF z ξ *
        ‖unitaryOrbitPeakMap F ξ (2 * (2 * n + 2) * N) z‖ ≤
      crossDistConst n F.card *
        (1 / Real.sqrt (8 * ((2 * n + 2 : ℕ) : ℝ) * (N : ℝ))) := by
  classical
  let p : ℕ := 2 * n + 2
  have hp : 1 ≤ p := by dsimp [p]; omega
  have _hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  let r : ℝ := 1 / Real.sqrt (8 * (p : ℝ) * (N : ℝ))
  have hr_pos : 0 < r := by positivity
  have htc_pos : 0 < shellTailConst n F.card := shellTailConst_pos hn F.card
  have h1F : (1 : Matrix.unitaryGroup (Fin n) ℂ) ∈ F := (hFG _).mpr G₀.one_mem
  let S₀ : Finset (EuclideanSpace ℂ (Fin n)) := S.filter (fun ξ ↦ unitaryOrbitDist F hF z ξ < r)
  let S₁ : Finset (EuclideanSpace ℂ (Fin n)) := S.filter (fun ξ ↦ ¬ unitaryOrbitDist F hF z ξ < r)
  rw [← Finset.sum_filter_add_sum_filter_not S (fun ξ ↦ unitaryOrbitDist F hF z ξ < r)]
  have hS₀_le : ∑ ξ ∈ S₀, unitaryOrbitDist F hF z ξ * ‖unitaryOrbitPeakMap F ξ (2 * p * N) z‖ ≤
      (((4 * n + 1 : ℕ) : ℝ) ^ (2 * n)) * ((2 : ℝ) ^ F.card) * r := by
    have hS₀J : S₀ ⊆ J := (Finset.filter_subset _ S).trans hSJ
    have hcard := card_orbitBall_le hn hF hFG hr_pos 1 hJ_sep z hS₀J fun ξ hξ ↦ by
      simpa using (Finset.mem_filter.mp hξ).2.le
    have hcard_real : (S₀.card : ℝ) ≤ (((4 * n + 1 : ℕ) : ℝ) ^ (2 * n)) := by
      have hc : (S₀.card : ℝ) ≤ (((4 * n * 1 + 1) ^ (2 * n) : ℕ) : ℝ) := by exact_mod_cast hcard
      simpa using hc
    calc
      ∑ ξ ∈ S₀, unitaryOrbitDist F hF z ξ * ‖unitaryOrbitPeakMap F ξ (2 * p * N) z‖
        ≤ ∑ _ξ ∈ S₀, (r * (2 : ℝ) ^ F.card) := by
          refine Finset.sum_le_sum fun ξ hξ ↦ ?_
          have hlt := (Finset.mem_filter.mp hξ).2.le
          have hξ_sp : ξ ∈ Metric.sphere 0 1 := hJ_sp ξ (hS₀J hξ)
          exact mul_le_mul hlt (norm_unitaryOrbitPeakMap_le F hξ_sp _ hz)
            (norm_nonneg _) hr_pos.le
      _ = (S₀.card : ℝ) * (r * (2 : ℝ) ^ F.card) := by simp
      _ ≤ (((4 * n + 1 : ℕ) : ℝ) ^ (2 * n)) * (r * (2 : ℝ) ^ F.card) :=
          mul_le_mul_of_nonneg_right hcard_real (by positivity)
      _ = (((4 * n + 1 : ℕ) : ℝ) ^ (2 * n)) * ((2 : ℝ) ^ F.card) * r := by ring
  have hS₁_le : ∑ ξ ∈ S₁, unitaryOrbitDist F hF z ξ * ‖unitaryOrbitPeakMap F ξ (2 * p * N) z‖ ≤
      4 * shellTailConst n F.card * r := by
    let Kmax : ℕ := Nat.floor (2 / r)
    let shellOf : EuclideanSpace ℂ (Fin n) → ℕ := fun ξ ↦
      Nat.floor (unitaryOrbitDist F hF z ξ / r)
    have hS₁J : S₁ ⊆ J := (Finset.filter_subset _ S).trans hSJ
    have hmaps : ∀ ξ ∈ S₁, shellOf ξ ∈ Finset.Icc 1 Kmax := fun ξ hξ ↦ by
      rw [Finset.mem_Icc]
      have hge_r : r ≤ unitaryOrbitDist F hF z ξ := not_lt.mp (Finset.mem_filter.mp hξ).2
      have hle2 : unitaryOrbitDist F hF z ξ ≤ 2 :=
        unitaryOrbitDist_le_two hF h1F hz (sphere_subset_closedBall (hJ_sp ξ (hS₁J hξ)))
      exact ⟨Nat.le_floor ((le_div_iff₀ hr_pos).mpr (by simpa using hge_r)),
        Nat.floor_mono (div_le_div_of_nonneg_right hle2 hr_pos.le)⟩
    rw [sum_fiberwise_eq S₁ (Finset.Icc 1 Kmax) shellOf _ hmaps]
    have hfib : ∀ j ∈ Finset.Icc 1 Kmax,
        (∑ ξ ∈ S₁ with shellOf ξ = j,
          unitaryOrbitDist F hF z ξ * ‖unitaryOrbitPeakMap F ξ (2 * p * N) z‖) ≤
            (2 * shellTailConst n F.card * r) * (1 / (j : ℝ) ^ 2) := by
      intro j hj
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj1
      let Fib : Finset (EuclideanSpace ℂ (Fin n)) := S₁.filter (fun x ↦ shellOf x = j)
      have hFibJ : Fib ⊆ J := (Finset.filter_subset _ S₁).trans hS₁J
      have hFib_ball : ∀ ξ ∈ Fib, unitaryOrbitDist F hF z ξ ≤ ((2 * j : ℕ) : ℝ) * r := by
        intro ξ hξ
        have hfl : shellOf ξ = j := (Finset.mem_filter.mp hξ).2
        have hlt1 : unitaryOrbitDist F hF z ξ / r < (j : ℝ) + 1 := by
          simpa [shellOf, hfl] using Nat.lt_floor_add_one (unitaryOrbitDist F hF z ξ / r)
        have hj_le2j : (j : ℝ) + 1 ≤ ((2 * j : ℕ) : ℝ) := by
          push_cast
          have : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
          linarith
        exact (div_le_iff₀ hr_pos).mp (hlt1.le.trans hj_le2j)
      have hcard := card_orbitBall_le hn hF hFG hr_pos (2 * j) hJ_sep z hFibJ hFib_ball
      have hcard_le : Fib.card ≤ (9 * n * j) ^ (2 * n) :=
        hcard.trans (Nat.pow_le_pow_left (by nlinarith) (2 * n))
      have hcard_real : (Fib.card : ℝ) ≤ ((9 * (n : ℝ)) ^ (2 * n)) * (j : ℝ) ^ (2 * n) := by
        have hc : (Fib.card : ℝ) ≤ (((9 * n * j) ^ (2 * n) : ℕ) : ℝ) := by exact_mod_cast hcard_le
        refine hc.trans (le_of_eq ?_)
        push_cast
        ring
      have hterm : ∀ ξ ∈ Fib,
          unitaryOrbitDist F hF z ξ * ‖unitaryOrbitPeakMap F ξ (2 * p * N) z‖ ≤
            (2 * (j : ℝ) * r) *
              ((2 : ℝ) ^ F.card * (32 * (p : ℝ)) ^ p / (j : ℝ) ^ (2 * p)) := by
        intro ξ hξ
        have hfl : shellOf ξ = j := (Finset.mem_filter.mp hξ).2
        have hge_div : (j : ℝ) ≤ unitaryOrbitDist F hF z ξ / r := by
          rw [← hfl]
          exact Nat.floor_le (div_nonneg (unitaryOrbitDist_nonneg hF z ξ) hr_pos.le)
        have hge_dist : (j : ℝ) / Real.sqrt (8 * (p : ℝ) * (N : ℝ)) ≤
            unitaryOrbitDist F hF z ξ := by
          have hmul := (le_div_iff₀ hr_pos).mp hge_div
          simpa [r, div_eq_mul_inv] using hmul
        have hpk := norm_unitaryOrbitPeakMap_le_of_le_orbitDist hF (hJ_sp ξ (hFibJ hξ)) hz
          hp hN hj1 hge_dist
        have hd_le : unitaryOrbitDist F hF z ξ ≤ 2 * (j : ℝ) * r := by
          simpa [mul_assoc] using hFib_ball ξ hξ
        refine mul_le_mul hd_le (hpk.trans (le_of_eq ?_)) (norm_nonneg _) (by positivity)
        rw [div_pow, ← pow_mul]
        ring
      have hpow_ge : (j : ℝ) ^ (2 * n + 3) ≤ (j : ℝ) ^ (2 * p) := by
        have hj_ge1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
        exact pow_le_pow_right₀ hj_ge1 (by dsimp [p]; omega)
      have hdiv_eq : (j : ℝ) ^ (2 * n + 1) / (j : ℝ) ^ (2 * n + 3) = 1 / (j : ℝ) ^ 2 := by
        rw [show 2 * n + 3 = (2 * n + 1) + 2 by omega, pow_add]
        field_simp [hj_pos.ne']
        ring
      calc
        (∑ ξ ∈ Fib, unitaryOrbitDist F hF z ξ * ‖unitaryOrbitPeakMap F ξ (2 * p * N) z‖)
          ≤ ∑ _ξ ∈ Fib,
              (2 * (j : ℝ) * r) *
                ((2 : ℝ) ^ F.card * (32 * (p : ℝ)) ^ p / (j : ℝ) ^ (2 * p)) :=
            Finset.sum_le_sum hterm
        _ = (Fib.card : ℝ) *
              ((2 * (j : ℝ) * r) *
                ((2 : ℝ) ^ F.card * (32 * (p : ℝ)) ^ p / (j : ℝ) ^ (2 * p))) := by
            simp
        _ ≤ (((9 * (n : ℝ)) ^ (2 * n)) * (j : ℝ) ^ (2 * n)) *
              ((2 * (j : ℝ) * r) *
                ((2 : ℝ) ^ F.card * (32 * (p : ℝ)) ^ p / (j : ℝ) ^ (2 * p))) :=
            mul_le_mul_of_nonneg_right hcard_real (by positivity)
        _ = (2 * shellTailConst n F.card * r) *
              ((j : ℝ) ^ (2 * n + 1) / (j : ℝ) ^ (2 * p)) := by
            dsimp [shellTailConst, p]
            ring
        _ ≤ (2 * shellTailConst n F.card * r) *
              ((j : ℝ) ^ (2 * n + 1) / (j : ℝ) ^ (2 * n + 3)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact div_le_div_of_nonneg_left (by positivity) (by positivity) hpow_ge
        _ = (2 * shellTailConst n F.card * r) * (1 / (j : ℝ) ^ 2) := by rw [hdiv_eq]
    have hsum2 : ∑ j ∈ Finset.Icc 1 Kmax, (1 / (j : ℝ) ^ 2) ≤ 2 := by
      by_cases hK0 : Kmax = 0
      · rw [hK0]
        simp
      · have hsplit : Finset.Icc 1 Kmax = insert 1 (Finset.Icc 2 Kmax) := by
          ext j
          simp only [Finset.mem_Icc, Finset.mem_insert]
          omega
        rw [hsplit, Finset.sum_insert (by simp)]
        have h2 := sum_Icc_inv_sq_le (M := Kmax) (le_rfl : 2 ≤ 2)
        norm_num at h2 ⊢
        linarith
    calc
      ∑ j ∈ Finset.Icc 1 Kmax,
          ∑ ξ ∈ S₁ with shellOf ξ = j,
            unitaryOrbitDist F hF z ξ * ‖unitaryOrbitPeakMap F ξ (2 * p * N) z‖
        ≤ ∑ j ∈ Finset.Icc 1 Kmax, (2 * shellTailConst n F.card * r) * (1 / (j : ℝ) ^ 2) :=
          Finset.sum_le_sum hfib
      _ = (2 * shellTailConst n F.card * r) * ∑ j ∈ Finset.Icc 1 Kmax, (1 / (j : ℝ) ^ 2) := by
          rw [← Finset.mul_sum]
      _ ≤ (2 * shellTailConst n F.card * r) * 2 :=
          mul_le_mul_of_nonneg_left hsum2 (by positivity)
      _ = 4 * shellTailConst n F.card * r := by ring
  calc
    (∑ ξ ∈ S₀, unitaryOrbitDist F hF z ξ * ‖unitaryOrbitPeakMap F ξ (2 * p * N) z‖) +
        (∑ ξ ∈ S₁, unitaryOrbitDist F hF z ξ * ‖unitaryOrbitPeakMap F ξ (2 * p * N) z‖)
      ≤ (((4 * n + 1 : ℕ) : ℝ) ^ (2 * n)) * ((2 : ℝ) ^ F.card) * r +
          4 * shellTailConst n F.card * r := add_le_add hS₀_le hS₁_le
    _ = crossDistConst n F.card * r := by
        dsimp [crossDistConst]
        ring

end ShellSums

/-! ### 3. Modular helper lemmas for the one-step modification -/

section OneStepModification

private lemma exists_lipschitz_closedBall_of_differentiable {n M : ℕ}
    {f : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin M)} (hf : Differentiable ℂ f) :
    ∃ L > 0, ∀ x ∈ Metric.closedBall 0 1, ∀ y ∈ Metric.closedBall 0 1,
      ‖f x - f y‖ ≤ L * ‖x - y‖ := by
  have hcb2_ne : (Metric.closedBall (0 : EuclideanSpace ℂ (Fin n)) 2).Nonempty :=
    ⟨0, mem_closedBall_self (by norm_num)⟩
  obtain ⟨zMax, _, hzMax⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℂ (Fin n)) 2).exists_isMaxOn hcb2_ne
      hf.continuous.continuousOn.norm
  let Bf : ℝ := ‖f zMax‖ + 1
  have _hBf_pos : 0 < Bf := by positivity
  refine ⟨2 * Bf, by positivity, ?_⟩
  have hfderiv_le : ∀ w ∈ Metric.closedBall (0 : EuclideanSpace ℂ (Fin n)) 1,
      ‖fderiv ℂ f w‖ ≤ 2 * Bf := by
    intro w hw
    rw [mem_closedBall_zero_iff] at hw
    have hsub2 : ∀ y ∈ Metric.ball w 1, ‖f y‖ ≤ Bf := by
      intro y hy
      have hy_cb2 : y ∈ Metric.closedBall 0 2 := by
        rw [mem_ball, dist_eq_norm] at hy
        rw [mem_closedBall_zero_iff]
        calc
          ‖y‖ ≤ ‖y - w‖ + ‖w‖ := norm_le_norm_sub_add y w
          _ ≤ 1 + 1 := add_le_add hy.le hw
          _ = 2 := by norm_num
      exact (hzMax hy_cb2).trans (by dsimp [Bf]; linarith)
    simpa using TauCeti.norm_fderiv_le_of_forall_mem_ball_norm_le
      hf.differentiableOn zero_lt_one hsub2
  intro x hx y hy
  exact Convex.norm_image_sub_le_of_norm_fderiv_le (fun w _ ↦ hf w) hfderiv_le
    (convex_closedBall 0 1) hy hx

private lemma exists_nat_inv_sqrt_le {p : ℕ} (hp : 1 ≤ p) {rTarget : ℝ} (hr : 0 < rTarget) :
    ∃ N : ℕ, 1 ≤ N ∧ 1 / Real.sqrt (8 * (p : ℝ) * (N : ℝ)) ≤ rTarget := by
  have _hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  let N : ℕ := Nat.ceil (1 / (8 * (p : ℝ) * rTarget ^ 2)) + 1
  refine ⟨N, Nat.le_add_left 1 _, ?_⟩
  have _hN_pos : (0 : ℝ) < (N : ℝ) := by
    have : 1 ≤ N := Nat.le_add_left 1 _
    exact_mod_cast this
  have hgt : 1 / (8 * (p : ℝ) * rTarget ^ 2) < (N : ℝ) := by
    have hlt_nat : Nat.ceil (1 / (8 * (p : ℝ) * rTarget ^ 2)) < N := Nat.lt_succ_self _
    exact (Nat.le_ceil _).trans_lt (Nat.cast_lt.mpr hlt_nat)
  have hden_pos : 0 < 8 * (p : ℝ) * (N : ℝ) := by positivity
  have hmul_gt : 1 < rTarget ^ 2 * (8 * (p : ℝ) * (N : ℝ)) := by
    have h1 := (div_lt_iff₀ (by positivity : 0 < 8 * (p : ℝ) * rTarget ^ 2)).mp hgt
    linarith
  have hsq_lt : (1 / Real.sqrt (8 * (p : ℝ) * (N : ℝ))) ^ 2 < rTarget ^ 2 := by
    rw [div_pow, one_pow, Real.sq_sqrt hden_pos.le]
    exact (div_lt_iff₀ hden_pos).mpr hmul_gt
  have hnn : 0 ≤ 1 / Real.sqrt (8 * (p : ℝ) * (N : ℝ)) := by positivity
  nlinarith

private lemma lt_of_sq_lt_sq_of_pos {a b : ℝ} (hb : 0 < b) (hsq : a ^ 2 < b ^ 2) : a < b := by
  by_contra! hge
  have : b ^ 2 ≤ a ^ 2 := sq_le_sq' (by linarith) hge
  linarith

private lemma le_of_sq_le_sq_of_nonneg {a b : ℝ} (hb : 0 ≤ b) (hsq : a ^ 2 ≤ b ^ 2) :
    a ≤ b := by
  nlinarith

/-- Assembled `K`-block bump modification map for a given active net `Jact`, coloring `col`,
amplitudes `αOf`, and orthogonal embeddings `ιOf`. -/
private noncomputable def stepModMap {n K : ℕ}
    (F : Finset (Matrix.unitaryGroup (Fin n) ℂ)) (E : ℕ)
    (Jact : Finset (EuclideanSpace ℂ (Fin n)))
    (col : EuclideanSpace ℂ (Fin n) → Fin K)
    (αOf : EuclideanSpace ℂ (Fin n) → ℝ)
    (ιOf : EuclideanSpace ℂ (Fin n) →
      (EuclideanSpace ℂ (Fin F.card) →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (F.card + 1))))
    (z : EuclideanSpace ℂ (Fin n)) : EuclideanSpace ℂ (Fin (K * (F.card + 1))) :=
  euclideanBlockAssemble fun c ↦
    ∑ ξ ∈ Jact with col ξ = c,
      ((αOf ξ : ℂ)) • ιOf ξ (unitaryOrbitPeakMap F ξ E z)

private lemma differentiable_stepModMap {n K : ℕ}
    (F : Finset (Matrix.unitaryGroup (Fin n) ℂ)) (E : ℕ)
    (Jact : Finset (EuclideanSpace ℂ (Fin n)))
    (col : EuclideanSpace ℂ (Fin n) → Fin K)
    (αOf : EuclideanSpace ℂ (Fin n) → ℝ)
    (ιOf : EuclideanSpace ℂ (Fin n) →
      (EuclideanSpace ℂ (Fin F.card) →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (F.card + 1)))) :
    Differentiable ℂ (stepModMap F E Jact col αOf ιOf) :=
  differentiable_euclideanBlockAssemble fun _ ↦ Differentiable.fun_sum fun ξ _ ↦
    ((ιOf ξ).toContinuousLinearMap.differentiable.comp
      (differentiable_unitaryOrbitPeakMap F ξ E)).const_smul ((αOf ξ : ℂ))

private lemma stepModMap_unitary_invariant {n K : ℕ}
    {G₀ : Subgroup (Matrix.unitaryGroup (Fin n) ℂ)}
    {F : Finset (Matrix.unitaryGroup (Fin n) ℂ)} (hFG : ∀ U, U ∈ F ↔ U ∈ G₀)
    (E : ℕ) (Jact : Finset (EuclideanSpace ℂ (Fin n)))
    (col : EuclideanSpace ℂ (Fin n) → Fin K)
    (αOf : EuclideanSpace ℂ (Fin n) → ℝ)
    (ιOf : EuclideanSpace ℂ (Fin n) →
      (EuclideanSpace ℂ (Fin F.card) →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (F.card + 1))))
    {U : Matrix.unitaryGroup (Fin n) ℂ} (hU : U ∈ G₀)
    (z : EuclideanSpace ℂ (Fin n)) :
    stepModMap F E Jact col αOf ιOf (unitaryLinearIsometryEquiv U z) =
      stepModMap F E Jact col αOf ιOf z := by
  dsimp only [stepModMap]
  congr 1
  ext c : 1
  refine Finset.sum_congr rfl fun ξ _ ↦ ?_
  rw [unitaryOrbitPeakMap_unitary_invariant hFG ξ E hU z]

private lemma stepModMap_norm_and_local_lower {n : ℕ} (hn : 1 ≤ n)
    {G₀ : Subgroup (Matrix.unitaryGroup (Fin n) ℂ)}
    {F : Finset (Matrix.unitaryGroup (Fin n) ℂ)} (hF : F.Nonempty)
    (hFG : ∀ U, U ∈ F ↔ U ∈ G₀) {N Λ₀ : ℕ} (hN : 1 ≤ N) (hΛ₀ : 2 ≤ Λ₀)
    (hΛ₀_tail : 2 * shellTailConst n F.card / (Λ₀ : ℝ) ≤
      (1 / ((F.card : ℝ) * (2 : ℝ) ^ F.card)) / 4)
    {J Jact : Finset (EuclideanSpace ℂ (Fin n))}
    (hJ_sp : ∀ ξ ∈ J, ξ ∈ Metric.sphere 0 1)
    (hJ_sep : ∀ ξ₁ ∈ J, ∀ ξ₂ ∈ J, ξ₁ ≠ ξ₂ →
      1 / Real.sqrt (8 * ((2 * n + 2 : ℕ) : ℝ) * (N : ℝ)) ≤ unitaryOrbitDist F hF ξ₁ ξ₂)
    (hJact_sub : Jact ⊆ J)
    {col : EuclideanSpace ℂ (Fin n) → Fin ((8 * n * Λ₀ + 1) ^ (2 * n))}
    (hcol : ∀ ξ₁ ∈ J, ∀ ξ₂ ∈ J, ξ₁ ≠ ξ₂ → col ξ₁ = col ξ₂ →
      (2 * (Λ₀ : ℝ)) * (1 / Real.sqrt (8 * ((2 * n + 2 : ℕ) : ℝ) * (N : ℝ))) ≤
        unitaryOrbitDist F hF ξ₁ ξ₂)
    {μ : ℝ} (hμ_pos : 0 < μ)
    {αOf : EuclideanSpace ℂ (Fin n) → ℝ}
    (hα_bounds : ∀ ξ ∈ Jact,
      (Real.sqrt μ / (16 * Real.sqrt (((8 * n * Λ₀ + 1) ^ (2 * n) : ℕ) : ℝ) *
        (2 : ℝ) ^ F.card)) ≤ αOf ξ ∧
      αOf ξ ≤ Real.sqrt μ / (8 * Real.sqrt (((8 * n * Λ₀ + 1) ^ (2 * n) : ℕ) : ℝ) *
        (2 : ℝ) ^ F.card))
    (ιOf : EuclideanSpace ℂ (Fin n) →
      (EuclideanSpace ℂ (Fin F.card) →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (F.card + 1)))) :
    let g := stepModMap F (2 * (2 * n + 2) * N) Jact col αOf ιOf
    let K := (8 * n * Λ₀ + 1) ^ (2 * n)
    let c₁ : ℝ := 1 / ((F.card : ℝ) * (2 : ℝ) ^ F.card)
    let C₂ : ℝ := (2 : ℝ) ^ F.card
    (∀ z ∈ Metric.closedBall 0 1, ‖g z‖ ≤ (1 / 4 : ℝ) * Real.sqrt μ) ∧
    (∀ ζ ∈ Metric.sphere 0 1, ∀ ξ₀ ∈ Jact,
      unitaryOrbitDist F hF ζ ξ₀ <
        1 / Real.sqrt (8 * ((2 * n + 2 : ℕ) : ℝ) * (N : ℝ)) →
      (c₁ / (32 * Real.sqrt (K : ℝ) * C₂)) * Real.sqrt μ ≤ ‖g ζ‖) := by
  classical
  intro g K c₁ C₂
  let p : ℕ := 2 * n + 2
  have hp_ge1 : 1 ≤ p := by dsimp [p]; omega
  let r : ℝ := 1 / Real.sqrt (8 * (p : ℝ) * (N : ℝ))
  have hr_pos : 0 < r := by
    have : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_ge1
    have : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    positivity
  have hK_pos : 1 ≤ K := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have hK_real_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK_pos
  have hsqrtK_pos : 0 < Real.sqrt (K : ℝ) := Real.sqrt_pos.mpr hK_real_pos
  have hsqrtK_ge1 : (1 : ℝ) ≤ Real.sqrt (K : ℝ) :=
    Real.one_le_sqrt.mpr (by exact_mod_cast hK_pos)
  have hm_pos : 1 ≤ F.card := Finset.card_pos.mpr hF
  have hc₁_pos : 0 < c₁ := by
    have : (0 : ℝ) < (F.card : ℝ) := by exact_mod_cast hm_pos
    dsimp [c₁]
    positivity
  have hC₂_pos : 0 < C₂ := by dsimp [C₂]; positivity
  have hc₁_le_C₂ : c₁ ≤ C₂ := by
    have hm1 : (1 : ℝ) ≤ (F.card : ℝ) := by exact_mod_cast hm_pos
    have hpow1 : (1 : ℝ) ≤ C₂ := one_le_pow₀ (by norm_num)
    have hc₁_le1 : c₁ ≤ 1 := div_le_one_of_le₀ (by dsimp [C₂] at hpow1; nlinarith) (by positivity)
    linarith
  let αmax : ℝ := Real.sqrt μ / (8 * Real.sqrt (K : ℝ) * C₂)
  have hαmax_pos : 0 < αmax := by positivity
  let bumpOf : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n) →
      EuclideanSpace ℂ (Fin (F.card + 1)) := fun ξ z ↦
    ((αOf ξ : ℂ)) • ιOf ξ (unitaryOrbitPeakMap F ξ (2 * p * N) z)
  have hbump_norm : ∀ ξ ∈ Jact, ∀ z,
      ‖bumpOf ξ z‖ = αOf ξ * ‖unitaryOrbitPeakMap F ξ (2 * p * N) z‖ := fun ξ hξ z ↦ by
    have hge : αmax / 2 ≤ αOf ξ := by
      have h1 := (hα_bounds ξ hξ).1
      have hrew : αmax / 2 =
          Real.sqrt μ / (16 * Real.sqrt (K : ℝ) * C₂) := by dsimp [αmax]; ring
      rwa [hrew]
    have hα_nn : 0 ≤ αOf ξ := by linarith only [hge, hαmax_pos]
    simp [bumpOf, norm_smul, abs_of_nonneg hα_nn]
  let nearSet : Fin K → EuclideanSpace ℂ (Fin n) → Finset (EuclideanSpace ℂ (Fin n)) :=
    fun c z ↦ (Jact.filter (fun x ↦ col x = c)).filter
      (fun ξ ↦ unitaryOrbitDist F hF z ξ < (Λ₀ : ℝ) * r)
  let farSet : Fin K → EuclideanSpace ℂ (Fin n) → Finset (EuclideanSpace ℂ (Fin n)) :=
    fun c z ↦ (Jact.filter (fun x ↦ col x = c)).filter
      (fun ξ ↦ ¬ unitaryOrbitDist F hF z ξ < (Λ₀ : ℝ) * r)
  let Lvec : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin (K * (F.card + 1))) :=
    fun z ↦ euclideanBlockAssemble (fun c ↦ ∑ ξ ∈ nearSet c z, bumpOf ξ z)
  let Tvec : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin (K * (F.card + 1))) :=
    fun z ↦ euclideanBlockAssemble (fun c ↦ ∑ ξ ∈ farSet c z, bumpOf ξ z)
  have hg_split : ∀ z, g z = Lvec z + Tvec z := fun z ↦ by
    dsimp only [g, stepModMap, Lvec, Tvec]
    rw [← euclideanBlockAssemble_add]
    congr 1
    ext c : 1
    exact (Finset.sum_filter_add_sum_filter_not
      (Jact.filter (fun x ↦ col x = c))
      (fun ξ ↦ unitaryOrbitDist F hF z ξ < (Λ₀ : ℝ) * r)
      (fun ξ ↦ bumpOf ξ z)).symm
  have hnear_sub : ∀ (c : Fin K) (z : EuclideanSpace ℂ (Fin n)),
      ∀ ξ₁ ∈ nearSet c z, ∀ ξ₂ ∈ nearSet c z, ξ₁ = ξ₂ := by
    intro c z ξ₁ h₁ ξ₂ h₂
    by_contra hne
    have h₁a := Finset.mem_filter.mp (Finset.mem_filter.mp h₁).1
    have h₂a := Finset.mem_filter.mp (Finset.mem_filter.mp h₂).1
    have hd₁ : unitaryOrbitDist F hF z ξ₁ < (Λ₀ : ℝ) * r := (Finset.mem_filter.mp h₁).2
    have hd₂ : unitaryOrbitDist F hF z ξ₂ < (Λ₀ : ℝ) * r := (Finset.mem_filter.mp h₂).2
    have hsep_c := hcol ξ₁ (hJact_sub h₁a.1) ξ₂ (hJact_sub h₂a.1) hne (h₁a.2.trans h₂a.2.symm)
    have htri := unitaryOrbitDist_triangle hF hFG ξ₁ z ξ₂
    rw [unitaryOrbitDist_comm hF hFG ξ₁ z] at htri
    linarith only [hd₁, hd₂, hsep_c, htri]
  have hL_norm : ∀ z ∈ Metric.closedBall 0 1, ‖Lvec z‖ ≤ Real.sqrt μ / 8 := by
    intro z hz
    have hblock_le : ∀ c : Fin K,
        ‖∑ ξ ∈ nearSet c z, bumpOf ξ z‖ ≤ Real.sqrt μ / (8 * Real.sqrt (K : ℝ)) := by
      intro c
      by_cases hne_c : (nearSet c z).Nonempty
      · obtain ⟨ξ₀, hξ₀⟩ := hne_c
        have heq_sing : nearSet c z = {ξ₀} :=
          Finset.eq_singleton_iff_unique_mem.mpr
            ⟨hξ₀, fun ξ hξ ↦ hnear_sub c z ξ hξ ξ₀ hξ₀⟩
        have hξ₀_act : ξ₀ ∈ Jact := (Finset.mem_filter.mp (Finset.mem_filter.mp hξ₀).1).1
        rw [heq_sing, Finset.sum_singleton, hbump_norm ξ₀ hξ₀_act z]
        calc
          αOf ξ₀ * ‖unitaryOrbitPeakMap F ξ₀ (2 * p * N) z‖
            ≤ αmax * C₂ := mul_le_mul (hα_bounds ξ₀ hξ₀_act).2
                (norm_unitaryOrbitPeakMap_le F (hJ_sp ξ₀ (hJact_sub hξ₀_act)) _ hz)
                (norm_nonneg _) hαmax_pos.le
          _ = Real.sqrt μ / (8 * Real.sqrt (K : ℝ)) := by
              dsimp [αmax]
              field_simp [hsqrtK_pos.ne', hC₂_pos.ne']
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne_c, Finset.sum_empty, norm_zero]
        positivity
    have hsq : ‖Lvec z‖ ^ 2 ≤ (Real.sqrt μ / 8) ^ 2 := by
      rw [norm_sq_euclideanBlockAssemble]
      calc
        ∑ c : Fin K, ‖∑ ξ ∈ nearSet c z, bumpOf ξ z‖ ^ 2
          ≤ ∑ _c : Fin K, (Real.sqrt μ / (8 * Real.sqrt (K : ℝ))) ^ 2 :=
            Finset.sum_le_sum fun c _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hblock_le c) 2
        _ = (K : ℝ) * (Real.sqrt μ / (8 * Real.sqrt (K : ℝ))) ^ 2 := by simp
        _ = (Real.sqrt μ / 8) ^ 2 := by
            rw [div_pow, mul_pow, Real.sq_sqrt hK_real_pos.le]
            field_simp [hK_real_pos.ne']
    exact le_of_sq_le_sq_of_nonneg (by positivity) hsq
  have hT_norm : ∀ z ∈ Metric.closedBall 0 1, ‖Tvec z‖ ≤ (c₁ / 4) * αmax := by
    intro z hz
    let farAll : Finset (EuclideanSpace ℂ (Fin n)) :=
      Jact.filter (fun ξ ↦ ¬ unitaryOrbitDist F hF z ξ < (Λ₀ : ℝ) * r)
    have htail := sum_far_unitaryOrbitPeakMap_le hn hF hFG hN hΛ₀ hJ_sp hJ_sep
      ((Finset.filter_subset _ Jact).trans hJact_sub) hz
      (fun ξ hξ ↦ not_lt.mp (Finset.mem_filter.mp hξ).2)
    have hpart : ∀ c : Fin K, farSet c z = farAll.filter (fun x ↦ col x = c) := fun c ↦ by
      ext ξ
      simp only [farSet, farAll, Finset.mem_filter]
      tauto
    calc
      ‖Tvec z‖
        ≤ ∑ c : Fin K, ‖∑ ξ ∈ farSet c z, bumpOf ξ z‖ := norm_euclideanBlockAssemble_le_sum _
      _ ≤ ∑ c : Fin K, ∑ ξ ∈ farAll with col ξ = c, ‖bumpOf ξ z‖ := by
          refine Finset.sum_le_sum fun c _ ↦ ?_
          rw [hpart c]
          exact norm_sum_le _ _
      _ = ∑ ξ ∈ farAll, ‖bumpOf ξ z‖ :=
          (sum_fiberwise_eq farAll Finset.univ col _ fun _ _ ↦ Finset.mem_univ _).symm
      _ ≤ αmax * ∑ ξ ∈ farAll, ‖unitaryOrbitPeakMap F ξ (2 * p * N) z‖ := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun ξ hξ ↦ ?_
          have hξ_act : ξ ∈ Jact := (Finset.mem_filter.mp hξ).1
          rw [hbump_norm ξ hξ_act z]
          exact mul_le_mul_of_nonneg_right (hα_bounds ξ hξ_act).2 (norm_nonneg _)
      _ ≤ αmax * (2 * shellTailConst n F.card / (Λ₀ : ℝ)) :=
          mul_le_mul_of_nonneg_left htail hαmax_pos.le
      _ ≤ αmax * (c₁ / 4) := mul_le_mul_of_nonneg_left hΛ₀_tail hαmax_pos.le
      _ = (c₁ / 4) * αmax := by ring
  refine ⟨fun z hz ↦ ?_, fun ζ hζ ξ₀ hξ₀_act hdist₀ ↦ ?_⟩
  · have hT_le : ‖Tvec z‖ ≤ Real.sqrt μ / 32 := by
      calc
        ‖Tvec z‖ ≤ (c₁ / 4) * αmax := hT_norm z hz
        _ ≤ (C₂ / 4) * αmax :=
            mul_le_mul_of_nonneg_right (by linarith only [hc₁_le_C₂]) hαmax_pos.le
        _ = Real.sqrt μ / (32 * Real.sqrt (K : ℝ)) := by
            dsimp [αmax]
            field_simp [hsqrtK_pos.ne', hC₂_pos.ne']
            ring
        _ ≤ Real.sqrt μ / 32 :=
            div_le_div_of_nonneg_left (Real.sqrt_nonneg μ) (by norm_num)
              (by linarith only [hsqrtK_ge1])
    rw [hg_split z]
    have hL := hL_norm z hz
    have htri := norm_add_le (Lvec z) (Tvec z)
    have hsq_nn := Real.sqrt_nonneg μ
    linarith only [htri, hL, hT_le, hsq_nn]
  · let c₀ : Fin K := col ξ₀
    have hdist₀_Λ : unitaryOrbitDist F hF ζ ξ₀ < (Λ₀ : ℝ) * r := by
      have hΛ₀_ge1 : (1 : ℝ) ≤ (Λ₀ : ℝ) := by
        have : 1 ≤ Λ₀ := by omega
        exact_mod_cast this
      exact hdist₀.trans_le (le_mul_of_one_le_left hr_pos.le hΛ₀_ge1)
    have hξ₀_near : ξ₀ ∈ nearSet c₀ ζ :=
      Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hξ₀_act, rfl⟩, hdist₀_Λ⟩
    have hnear_eq : nearSet c₀ ζ = {ξ₀} :=
      Finset.eq_singleton_iff_unique_mem.mpr
        ⟨hξ₀_near, fun ξ hξ ↦ hnear_sub c₀ ζ ξ hξ ξ₀ hξ₀_near⟩
    have hL_c₀ : euclideanBlockProj c₀ (Lvec ζ) = bumpOf ξ₀ ζ := by
      dsimp only [Lvec]
      rw [euclideanBlockProj_assemble, hnear_eq, Finset.sum_singleton]
    have hpk_ge := le_norm_unitaryOrbitPeakMap_of_orbitDist_le hF
      (hJ_sp ξ₀ (hJact_sub hξ₀_act)) hζ hp_ge1 hN hdist₀.le
    have hα_ge : αmax / 2 ≤ αOf ξ₀ := by
      have h1 := (hα_bounds ξ₀ hξ₀_act).1
      have hrew : αmax / 2 = Real.sqrt μ / (16 * Real.sqrt (K : ℝ) * C₂) := by
        dsimp [αmax]; ring
      rwa [hrew]
    have hbump₀_ge : (c₁ / 2) * αmax ≤ ‖bumpOf ξ₀ ζ‖ := by
      rw [hbump_norm ξ₀ hξ₀_act ζ]
      calc
        (c₁ / 2) * αmax = (αmax / 2) * c₁ := by ring
        _ ≤ αOf ξ₀ * ‖unitaryOrbitPeakMap F ξ₀ (2 * p * N) ζ‖ :=
            mul_le_mul hα_ge hpk_ge hc₁_pos.le (by linarith only [hα_ge, hαmax_pos])
    have hT_c₀_le : ‖euclideanBlockProj c₀ (Tvec ζ)‖ ≤ (c₁ / 4) * αmax :=
      (norm_euclideanBlockProj_le c₀ (Tvec ζ)).trans (hT_norm ζ (sphere_subset_closedBall hζ))
    have hgc₀ : euclideanBlockProj c₀ (g ζ) =
        bumpOf ξ₀ ζ + euclideanBlockProj c₀ (Tvec ζ) := by
      rw [hg_split ζ, euclideanBlockProj_add, hL_c₀]
    have htri := norm_sub_le (bumpOf ξ₀ ζ + euclideanBlockProj c₀ (Tvec ζ))
      (euclideanBlockProj c₀ (Tvec ζ))
    rw [add_sub_cancel_right] at htri
    have hpr_le := norm_euclideanBlockProj_le c₀ (g ζ)
    rw [hgc₀] at hpr_le
    have hg_ge : (c₁ / 4) * αmax ≤ ‖g ζ‖ := by
      linarith only [hbump₀_ge, hT_c₀_le, htri, hpr_le]
    have hrew : (c₁ / (32 * Real.sqrt (K : ℝ) * C₂)) * Real.sqrt μ = (c₁ / 4) * αmax := by
      dsimp [αmax]
      ring
    rwa [hrew]

private lemma stepModMap_cross_and_far_le {n K : ℕ} (hn : 1 ≤ n)
    {G₀ : Subgroup (Matrix.unitaryGroup (Fin n) ℂ)}
    {F : Finset (Matrix.unitaryGroup (Fin n) ℂ)} (hF : F.Nonempty)
    (hFG : ∀ U, U ∈ F ↔ U ∈ G₀) {N : ℕ} (hN : 1 ≤ N)
    {J Jact : Finset (EuclideanSpace ℂ (Fin n))}
    (hJ_sp : ∀ ξ ∈ J, ξ ∈ Metric.sphere 0 1)
    (hJ_sep : ∀ ξ₁ ∈ J, ∀ ξ₂ ∈ J, ξ₁ ≠ ξ₂ →
      1 / Real.sqrt (8 * ((2 * n + 2 : ℕ) : ℝ) * (N : ℝ)) ≤ unitaryOrbitDist F hF ξ₁ ξ₂)
    (hJact_sub : Jact ⊆ J)
    (col : EuclideanSpace ℂ (Fin n) → Fin K)
    {αmax : ℝ} (hαmax_pos : 0 < αmax)
    {αOf : EuclideanSpace ℂ (Fin n) → ℝ}
    (hα_nn : ∀ ξ ∈ Jact, 0 ≤ αOf ξ) (hα_le : ∀ ξ ∈ Jact, αOf ξ ≤ αmax)
    {f : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin (K * (F.card + 1)))}
    (hf_inv : ∀ U ∈ G₀, ∀ z, f (unitaryLinearIsometryEquiv U z) = f z)
    {Lf : ℝ} (hLf_pos : 0 < Lf)
    (hf_lip : ∀ x ∈ Metric.closedBall 0 1, ∀ y ∈ Metric.closedBall 0 1,
      ‖f x - f y‖ ≤ Lf * ‖x - y‖)
    {ιOf : EuclideanSpace ℂ (Fin n) →
      (EuclideanSpace ℂ (Fin F.card) →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (F.card + 1)))}
    (hι_orth : ∀ ξ v, inner ℂ (euclideanBlockProj (col ξ) (f ξ)) (ιOf ξ v) = 0) :
    let g := stepModMap F (2 * (2 * n + 2) * N) Jact col αOf ιOf
    let r : ℝ := 1 / Real.sqrt (8 * ((2 * n + 2 : ℕ) : ℝ) * (N : ℝ))
    (∀ ζ ∈ Metric.sphere 0 1,
      |2 * RCLike.re (inner ℂ (f ζ) (g ζ))| ≤
        (2 * Lf * crossDistConst n F.card * αmax + 1) * r) ∧
    (∀ ζ ∈ Metric.sphere 0 1, ∀ Λfar : ℕ, 2 ≤ Λfar →
      (∀ ξ ∈ Jact, (Λfar : ℝ) * r ≤ unitaryOrbitDist F hF ζ ξ) →
      ‖g ζ‖ ≤ αmax * (2 * shellTailConst n F.card / (Λfar : ℝ))) := by
  classical
  intro g r
  let p : ℕ := 2 * n + 2
  have hr_pos : 0 < r := by
    have : (0 : ℝ) < (p : ℝ) := by dsimp [p]; positivity
    have : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    positivity
  let bumpOf : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n) →
      EuclideanSpace ℂ (Fin (F.card + 1)) := fun ξ z ↦
    ((αOf ξ : ℂ)) • ιOf ξ (unitaryOrbitPeakMap F ξ (2 * p * N) z)
  have hbump_norm : ∀ ξ ∈ Jact, ∀ z,
      ‖bumpOf ξ z‖ = αOf ξ * ‖unitaryOrbitPeakMap F ξ (2 * p * N) z‖ := fun ξ hξ z ↦ by
    simp [bumpOf, norm_smul, abs_of_nonneg (hα_nn ξ hξ)]
  refine ⟨fun ζ hζ ↦ ?_, fun ζ hζ Λfar hΛfar hall_far ↦ ?_⟩
  · have hζ_cb : ζ ∈ Metric.closedBall 0 1 := sphere_subset_closedBall hζ
    have hinner_eq : inner ℂ (f ζ) (g ζ) =
        ∑ ξ ∈ Jact, inner ℂ (euclideanBlockProj (col ξ) (f ζ)) (bumpOf ξ ζ) := by
      rw [inner_eq_sum_euclideanBlockProj]
      have hblocks : ∀ c : Fin K,
          inner ℂ (euclideanBlockProj c (f ζ)) (euclideanBlockProj c (g ζ)) =
            ∑ ξ ∈ Jact with col ξ = c,
              inner ℂ (euclideanBlockProj (col ξ) (f ζ)) (bumpOf ξ ζ) := by
        intro c
        dsimp only [g, stepModMap]
        rw [euclideanBlockProj_assemble, inner_sum]
        refine Finset.sum_congr rfl fun ξ hξ ↦ ?_
        rw [(Finset.mem_filter.mp hξ).2]
      simp_rw [hblocks]
      exact (sum_fiberwise_eq Jact Finset.univ col _ fun _ _ ↦ Finset.mem_univ _).symm
    have hterm_le : ∀ ξ ∈ Jact,
        ‖inner ℂ (euclideanBlockProj (col ξ) (f ζ)) (bumpOf ξ ζ)‖ ≤
          (Lf * αmax) *
            (unitaryOrbitDist F hF ζ ξ * ‖unitaryOrbitPeakMap F ξ (2 * p * N) ζ‖) := by
      intro ξ hξ
      obtain ⟨U, hUF, hEq⟩ := exists_mem_eq_unitaryOrbitDist hF ζ ξ
      have hUG : U ∈ G₀ := (hFG U).mp hUF
      have horth0 : inner ℂ (euclideanBlockProj (col ξ) (f ξ)) (bumpOf ξ ζ) = 0 := by
        rw [show bumpOf ξ ζ = (αOf ξ : ℂ) • ιOf ξ (unitaryOrbitPeakMap F ξ (2 * p * N) ζ) from rfl,
          inner_smul_right, hι_orth ξ _, mul_zero]
      have hdiff_in : inner ℂ (euclideanBlockProj (col ξ) (f ζ)) (bumpOf ξ ζ) =
          inner ℂ (euclideanBlockProj (col ξ)
            (f (unitaryLinearIsometryEquiv U ζ) - f ξ)) (bumpOf ξ ζ) := by
        rw [← hf_inv U hUG ζ, euclideanBlockProj_sub, inner_sub_left, horth0, sub_zero]
      rw [hdiff_in]
      calc
        ‖inner ℂ (euclideanBlockProj (col ξ)
            (f (unitaryLinearIsometryEquiv U ζ) - f ξ)) (bumpOf ξ ζ)‖
          ≤ ‖euclideanBlockProj (col ξ) (f (unitaryLinearIsometryEquiv U ζ) - f ξ)‖ *
              ‖bumpOf ξ ζ‖ := norm_inner_le_norm _ _
        _ ≤ ‖f (unitaryLinearIsometryEquiv U ζ) - f ξ‖ *
              (αmax * ‖unitaryOrbitPeakMap F ξ (2 * p * N) ζ‖) := by
            refine mul_le_mul (norm_euclideanBlockProj_le _ _) ?_ (norm_nonneg _) (norm_nonneg _)
            rw [hbump_norm ξ hξ ζ]
            exact mul_le_mul_of_nonneg_right (hα_le ξ hξ) (norm_nonneg _)
        _ ≤ (Lf * ‖unitaryLinearIsometryEquiv U ζ - ξ‖) *
              (αmax * ‖unitaryOrbitPeakMap F ξ (2 * p * N) ζ‖) :=
            mul_le_mul_of_nonneg_right
              (hf_lip _ (mapsTo_unitaryLinearIsometryEquiv_closedBall U hζ_cb) _
                (sphere_subset_closedBall (hJ_sp ξ (hJact_sub hξ))))
              (by positivity)
        _ = (Lf * αmax) *
              (unitaryOrbitDist F hF ζ ξ * ‖unitaryOrbitPeakMap F ξ (2 * p * N) ζ‖) := by
            rw [hEq]
            ring
    have hsum_dist := sum_orbitDist_mul_unitaryOrbitPeakMap_le hn hF hFG hN
      hJ_sp hJ_sep hJact_sub hζ_cb
    calc
      |2 * RCLike.re (inner ℂ (f ζ) (g ζ))|
        = 2 * |RCLike.re (inner ℂ (f ζ) (g ζ))| := by rw [abs_mul, abs_of_pos two_pos]
      _ ≤ 2 * ‖inner ℂ (f ζ) (g ζ)‖ :=
          mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) two_pos.le
      _ ≤ 2 * ∑ ξ ∈ Jact, ‖inner ℂ (euclideanBlockProj (col ξ) (f ζ)) (bumpOf ξ ζ)‖ := by
          rw [hinner_eq]
          exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) two_pos.le
      _ ≤ 2 * ∑ ξ ∈ Jact,
            (Lf * αmax) *
              (unitaryOrbitDist F hF ζ ξ * ‖unitaryOrbitPeakMap F ξ (2 * p * N) ζ‖) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm_le) two_pos.le
      _ = 2 * ((Lf * αmax) * ∑ ξ ∈ Jact,
            unitaryOrbitDist F hF ζ ξ * ‖unitaryOrbitPeakMap F ξ (2 * p * N) ζ‖) := by
          rw [← Finset.mul_sum]
      _ ≤ 2 * ((Lf * αmax) * (crossDistConst n F.card * r)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hsum_dist (by positivity)) two_pos.le
      _ ≤ (2 * Lf * crossDistConst n F.card * αmax + 1) * r := by linarith only [hr_pos]
  · have htail_far := sum_far_unitaryOrbitPeakMap_le hn hF hFG hN hΛfar
      hJ_sp hJ_sep hJact_sub (sphere_subset_closedBall hζ) hall_far
    calc
      ‖g ζ‖ ≤ ∑ c : Fin K, ‖∑ ξ ∈ Jact with col ξ = c, bumpOf ξ ζ‖ :=
          norm_euclideanBlockAssemble_le_sum _
      _ ≤ ∑ c : Fin K, ∑ ξ ∈ Jact with col ξ = c, ‖bumpOf ξ ζ‖ :=
          Finset.sum_le_sum fun c _ ↦ norm_sum_le _ _
      _ = ∑ ξ ∈ Jact, ‖bumpOf ξ ζ‖ :=
          (sum_fiberwise_eq Jact Finset.univ col _ fun _ _ ↦ Finset.mem_univ _).symm
      _ ≤ αmax * ∑ ξ ∈ Jact, ‖unitaryOrbitPeakMap F ξ (2 * p * N) ζ‖ := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun ξ hξ ↦ ?_
          rw [hbump_norm ξ hξ ζ]
          exact mul_le_mul_of_nonneg_right (hα_le ξ hξ) (norm_nonneg _)
      _ ≤ αmax * (2 * shellTailConst n F.card / (Λfar : ℝ)) :=
          mul_le_mul_of_nonneg_left htail_far hαmax_pos.le

/-- **One-step invariant boundary-modulus modification**: for `1 ≤ n` and any finite subgroup
`G₀ ≤ Matrix.unitaryGroup (Fin n) ℂ`, there exist a fixed target dimension `M ≥ 1` and a fixed
contraction factor `θ ∈ (0, 1)` such that for every entire `G₀`-invariant map `f`, every continuous
`G₀`-invariant boundary function `φ` on `Metric.sphere 0 1` with `‖f ζ‖ < φ ζ`, and every `μ > 0`
bounding `φ ζ ^ 2 - ‖f ζ‖ ^ 2` on `Metric.sphere 0 1`, there exists an entire `G₀`-invariant map
`g` bounded by `(1 / 4) * √μ` on `Metric.closedBall 0 1` satisfying `‖f ζ + g ζ‖ < φ ζ` and
`φ ζ ^ 2 - ‖f ζ + g ζ‖ ^ 2 ≤ (1 - θ) * μ` on `Metric.sphere 0 1`. -/
theorem exists_invariant_boundaryModulus_step {n : ℕ} (hn : 1 ≤ n)
    (G₀ : Subgroup (Matrix.unitaryGroup (Fin n) ℂ))
    (hG₀ : (G₀ : Set (Matrix.unitaryGroup (Fin n) ℂ)).Finite) :
    ∃ (M : ℕ) (θ : ℝ),
      1 ≤ M ∧ 0 < θ ∧ θ < 1 ∧
      ∀ (f : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin M))
        (φ : EuclideanSpace ℂ (Fin n) → ℝ) (μ : ℝ),
        Differentiable ℂ f →
        (∀ U ∈ G₀, ∀ z, f (unitaryLinearIsometryEquiv U z) = f z) →
        ContinuousOn φ (Metric.sphere 0 1) →
        (∀ U ∈ G₀, ∀ ζ ∈ Metric.sphere 0 1,
          φ (unitaryLinearIsometryEquiv U ζ) = φ ζ) →
        (∀ ζ ∈ Metric.sphere 0 1, ‖f ζ‖ < φ ζ) →
        0 < μ →
        (∀ ζ ∈ Metric.sphere 0 1, φ ζ ^ 2 - ‖f ζ‖ ^ 2 ≤ μ) →
        ∃ g : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin M),
          Differentiable ℂ g ∧
          (∀ U ∈ G₀, ∀ z, g (unitaryLinearIsometryEquiv U z) = g z) ∧
          (∀ ζ ∈ Metric.sphere 0 1, ‖f ζ + g ζ‖ < φ ζ) ∧
          (∀ ζ ∈ Metric.sphere 0 1,
            φ ζ ^ 2 - ‖f ζ + g ζ‖ ^ 2 ≤ (1 - θ) * μ) ∧
          ∀ z ∈ Metric.closedBall 0 1, ‖g z‖ ≤ (1 / 4 : ℝ) * Real.sqrt μ := by
  classical
  let F : Finset (Matrix.unitaryGroup (Fin n) ℂ) := hG₀.toFinset
  have hFG : ∀ U, U ∈ F ↔ U ∈ G₀ := fun U ↦ hG₀.mem_toFinset
  have hF_ne : F.Nonempty := ⟨1, (hFG 1).mpr G₀.one_mem⟩
  let m : ℕ := F.card
  have hm_pos : 1 ≤ m := Finset.card_pos.mpr hF_ne
  let c₁ : ℝ := 1 / ((m : ℝ) * (2 : ℝ) ^ m)
  let C₂ : ℝ := (2 : ℝ) ^ m
  have hc₁_pos : 0 < c₁ := by
    have : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
    positivity
  have hC₂_pos : 0 < C₂ := by positivity
  have hc₁_le_C₂ : c₁ ≤ C₂ := by
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_pos
    have hpow1 : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
    have hc₁_le1 : c₁ ≤ 1 := div_le_one_of_le₀ (by nlinarith) (by positivity)
    linarith
  let Λ₀ : ℕ := max 2 (Nat.ceil (8 * shellTailConst n m / c₁))
  have hΛ₀_ge2 : 2 ≤ Λ₀ := le_max_left _ _
  have hΛ₀_tail : 2 * shellTailConst n m / (Λ₀ : ℝ) ≤ c₁ / 4 := by
    have hΛ₀_pos : (0 : ℝ) < (Λ₀ : ℝ) := by
      have : 1 ≤ Λ₀ := by omega
      exact_mod_cast this
    have hge : 8 * shellTailConst n m / c₁ ≤ (Λ₀ : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 2 _)
    rw [div_le_div_iff₀ hΛ₀_pos (by norm_num)]
    linarith [(div_le_iff₀ hc₁_pos).mp hge]
  let K : ℕ := (8 * n * Λ₀ + 1) ^ (2 * n)
  have hK_pos : 1 ≤ K := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have hsqrtK_pos : 0 < Real.sqrt (K : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hK_pos)
  have hsqrtK_ge1 : (1 : ℝ) ≤ Real.sqrt (K : ℝ) :=
    Real.one_le_sqrt.mpr (by exact_mod_cast hK_pos)
  let θ : ℝ := (1 / 2 : ℝ) * (c₁ / (32 * Real.sqrt (K : ℝ) * C₂)) ^ 2
  have hθ_pos : 0 < θ := by positivity
  have hθ_le : θ ≤ 1 / 2048 := by
    have hquot_le : c₁ / (32 * Real.sqrt (K : ℝ) * C₂) ≤ 1 / 32 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have hden_ge : C₂ ≤ Real.sqrt (K : ℝ) * C₂ :=
        le_mul_of_one_le_left hC₂_pos.le hsqrtK_ge1
      linarith
    have hsq_le : (c₁ / (32 * Real.sqrt (K : ℝ) * C₂)) ^ 2 ≤ (1 / 32 : ℝ) ^ 2 :=
      sq_le_sq' (by linarith [show 0 ≤ c₁ / (32 * Real.sqrt (K : ℝ) * C₂) by positivity]) hquot_le
    dsimp [θ]
    linarith
  refine ⟨K * (m + 1), θ, Nat.mul_le_mul hK_pos (Nat.le_add_left 1 m), hθ_pos, by linarith, ?_⟩
  intro f φ μ hf_diff hf_inv hφ_cont hφ_inv hf_lt hμ_pos hμ_ub
  let S_sp : Set (EuclideanSpace ℂ (Fin n)) := Metric.sphere 0 1
  have hS_ne : S_sp.Nonempty := ⟨EuclideanSpace.single ⟨0, hn⟩ (1 : ℂ), by simp [S_sp]⟩
  let D : EuclideanSpace ℂ (Fin n) → ℝ := fun z ↦ φ z ^ 2 - ‖f z‖ ^ 2
  have hD_cont : ContinuousOn D S_sp :=
    (hφ_cont.pow 2).sub ((hf_diff.continuous.norm.pow 2).continuousOn)
  obtain ⟨ζMin, hζMin_sp, hζMin_le⟩ :=
    (isCompact_sphere (0 : EuclideanSpace ℂ (Fin n)) 1).exists_isMinOn hS_ne hD_cont
  let δmin : ℝ := D ζMin
  have hδmin_pos : 0 < δmin := by
    have hlt := hf_lt ζMin hζMin_sp
    have hnn := norm_nonneg (f ζMin)
    have hsq : ‖f ζMin‖ ^ 2 < φ ζMin ^ 2 := sq_lt_sq' (by linarith) hlt
    dsimp [δmin, D]
    linarith
  obtain ⟨δ_uc, hδ_uc_pos, hδ_uc⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_sphere (0 : EuclideanSpace ℂ (Fin n)) 1).uniformContinuousOn_of_continuous hD_cont)
    (μ / 16) (by positivity)
  let η₁ : ℝ := δ_uc / 2
  have hη₁_pos : 0 < η₁ := half_pos hδ_uc_pos
  have hD_osc : ∀ x ∈ S_sp, ∀ y ∈ S_sp, unitaryOrbitDist F hF_ne x y ≤ η₁ →
      |D x - D y| ≤ μ / 16 := by
    intro x hx y hy hdist
    obtain ⟨U, hUF, hEq⟩ := exists_mem_eq_unitaryOrbitDist hF_ne x y
    have hUG : U ∈ G₀ := (hFG U).mp hUF
    have hd_lt : dist (unitaryLinearIsometryEquiv U x) y < δ_uc := by
      rw [dist_eq_norm, hEq]
      exact hdist.trans_lt (by dsimp [η₁]; linarith)
    have hlt := hδ_uc (unitaryLinearIsometryEquiv U x)
      (mapsTo_unitaryLinearIsometryEquiv_sphere U hx) y hy hd_lt
    have hDU : D (unitaryLinearIsometryEquiv U x) = D x := by
      simp [D, hφ_inv U hUG x hx, hf_inv U hUG x]
    rw [Real.dist_eq, hDU] at hlt
    exact hlt.le
  obtain ⟨Lf, hLf_pos, hf_lip⟩ := exists_lipschitz_closedBall_of_differentiable hf_diff
  let γ : ℝ := 1 / (8 * Real.sqrt (K : ℝ) * C₂)
  have hγ_pos : 0 < γ := by positivity
  let αmax : ℝ := Real.sqrt μ / (8 * Real.sqrt (K : ℝ) * C₂)
  have hαmax_pos : 0 < αmax := by positivity
  have hcc_pos : 0 < crossDistConst n m := crossDistConst_pos hn m
  have htc_pos : 0 < shellTailConst n m := shellTailConst_pos hn m
  let rTarget : ℝ :=
    min (η₁ / 3)
      (min (min (δmin / 4) (θ * μ) / (2 * Lf * crossDistConst n m * αmax + 1))
        (Real.sqrt (δmin / 4) * η₁ / (3 * shellTailConst n m * αmax + 1)))
  have hrTarget_pos : 0 < rTarget := by dsimp [rTarget]; positivity
  obtain ⟨N, hN_pos, hr_le_target⟩ :=
    exists_nat_inv_sqrt_le (by omega : 1 ≤ 2 * n + 2) hrTarget_pos
  let r : ℝ := 1 / Real.sqrt (8 * ((2 * n + 2 : ℕ) : ℝ) * (N : ℝ))
  have hr_pos : 0 < r := by
    have : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
    positivity
  obtain ⟨J, hJ_sp, hJ_sep, hJ_cov⟩ :=
    exists_maximal_orbitSeparated_sphere_finset hn hF_ne hFG hr_pos
  obtain ⟨col, hcol⟩ := exists_orbitSeparated_coloring hn hF_ne hFG hr_pos Λ₀ hJ_sep
  let Jact : Finset (EuclideanSpace ℂ (Fin n)) := J.filter (fun ξ ↦ μ / 4 ≤ D ξ)
  have hJact_sub : Jact ⊆ J := Finset.filter_subset _ J
  choose ιOf hιOf_orth using fun ξ : EuclideanSpace ℂ (Fin n) ↦
    exists_linearIsometry_orthogonal_single m (euclideanBlockProj (col ξ) (f ξ))
  let αOf : EuclideanSpace ℂ (Fin n) → ℝ := fun ξ ↦ γ * Real.sqrt (D ξ)
  have hα_bounds : ∀ ξ ∈ Jact,
      (Real.sqrt μ / (16 * Real.sqrt (K : ℝ) * C₂)) ≤ αOf ξ ∧ αOf ξ ≤ αmax := by
    intro ξ hξ
    have hge : μ / 4 ≤ D ξ := (Finset.mem_filter.mp hξ).2
    have hle : D ξ ≤ μ := hμ_ub ξ (hJ_sp ξ (hJact_sub hξ))
    have hsqrt4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hsq_ge : Real.sqrt μ / 2 ≤ Real.sqrt (D ξ) := by
      have h1 := Real.sqrt_le_sqrt hge
      rwa [Real.sqrt_div hμ_pos.le, hsqrt4] at h1
    constructor
    · calc
        Real.sqrt μ / (16 * Real.sqrt (K : ℝ) * C₂) = γ * (Real.sqrt μ / 2) := by
          dsimp [γ]; ring
        _ ≤ γ * Real.sqrt (D ξ) := mul_le_mul_of_nonneg_left hsq_ge hγ_pos.le
    · calc
        γ * Real.sqrt (D ξ) ≤ γ * Real.sqrt μ :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hle) hγ_pos.le
        _ = αmax := by dsimp [γ, αmax]; ring
  let g := stepModMap F (2 * (2 * n + 2) * N) Jact col αOf ιOf
  obtain ⟨hg_norm, hg_local_lb⟩ := stepModMap_norm_and_local_lower hn hF_ne hFG hN_pos hΛ₀_ge2
    hΛ₀_tail hJ_sp hJ_sep hJact_sub hcol hμ_pos hα_bounds ιOf
  obtain ⟨hcross_raw, hg_far_ub⟩ := stepModMap_cross_and_far_le hn hF_ne hFG hN_pos hJ_sp hJ_sep
    hJact_sub col hαmax_pos
    (fun ξ hξ ↦ by
      have h1 := (hα_bounds ξ hξ).1
      have h2 : 0 < Real.sqrt μ / (16 * Real.sqrt (K : ℝ) * C₂) := by positivity
      linarith only [h1, h2])
    (fun ξ hξ ↦ (hα_bounds ξ hξ).2) hf_inv hLf_pos hf_lip hιOf_orth
  have hfg_sphere : ∀ ζ ∈ S_sp,
      ‖f ζ + g ζ‖ < φ ζ ∧ φ ζ ^ 2 - ‖f ζ + g ζ‖ ^ 2 ≤ (1 - θ) * μ := by
    intro ζ hζ
    have hφ_pos : 0 < φ ζ := (norm_nonneg (f ζ)).trans_lt (hf_lt ζ hζ)
    have hr_le2 : r ≤ min (δmin / 4) (θ * μ) / (2 * Lf * crossDistConst n m * αmax + 1) :=
      hr_le_target.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hden2_pos : 0 < 2 * Lf * crossDistConst n m * αmax + 1 := by positivity
    have hcross : |2 * RCLike.re (inner ℂ (f ζ) (g ζ))| ≤ min (δmin / 4) (θ * μ) :=
      (hcross_raw ζ hζ).trans ((le_div_iff₀' hden2_pos).mp hr_le2)
    have hcross_δ : |2 * RCLike.re (inner ℂ (f ζ) (g ζ))| ≤ δmin / 4 :=
      hcross.trans (min_le_left _ _)
    have hcross_θ : |2 * RCLike.re (inner ℂ (f ζ) (g ζ))| ≤ θ * μ :=
      hcross.trans (min_le_right _ _)
    have hexpand : ‖f ζ + g ζ‖ ^ 2 =
        ‖f ζ‖ ^ 2 + 2 * RCLike.re (inner ℂ (f ζ) (g ζ)) + ‖g ζ‖ ^ 2 :=
      norm_add_sq (𝕜 := ℂ) (f ζ) (g ζ)
    have hθμ_le : θ * μ ≤ (1 / 2048 : ℝ) * μ :=
      mul_le_mul_of_nonneg_right hθ_le hμ_pos.le
    have h_comb : (1 - θ) * μ = μ - θ * μ := by ring
    by_cases hD_low : D ζ ≤ μ / 8
    · have hr_le_η : r ≤ η₁ / 3 := hr_le_target.trans (min_le_left _ _)
      have h3_le : 3 ≤ η₁ / r := (le_div_iff₀ hr_pos).mpr (by linarith only [hr_le_η])
      let Λfar : ℕ := Nat.floor (η₁ / r)
      have hΛfar_ge2 : 2 ≤ Λfar := by
        have : 3 ≤ Λfar := Nat.le_floor h3_le
        omega
      have hΛfar_r_le : (Λfar : ℝ) * r ≤ η₁ :=
        (le_div_iff₀ hr_pos).mp (Nat.floor_le (by positivity))
      have hall_far : ∀ ξ ∈ Jact, (Λfar : ℝ) * r ≤ unitaryOrbitDist F hF_ne ζ ξ := by
        intro ξ hξ
        by_contra! hlt
        have hosc := hD_osc ζ hζ ξ (hJ_sp ξ (hJact_sub hξ)) (hlt.le.trans hΛfar_r_le)
        have hξ_ge : μ / 4 ≤ D ξ := (Finset.mem_filter.mp hξ).2
        have hsub := (abs_le.mp hosc).1
        linarith only [hD_low, hξ_ge, hsub, hμ_pos]
      have hinv_Λfar : 1 / (Λfar : ℝ) ≤ (3 * r) / (2 * η₁) := by
        have hΛfar_pos : (0 : ℝ) < (Λfar : ℝ) := by
          have : 1 ≤ Λfar := by omega
          exact_mod_cast this
        have hlt1 := Nat.lt_floor_add_one (η₁ / r)
        have h3_cast : (3 : ℝ) ≤ (Λfar : ℝ) := by exact_mod_cast Nat.le_floor h3_le
        have hdiv_le : η₁ / r ≤ (3 / 2 : ℝ) * (Λfar : ℝ) := by
          dsimp [Λfar] at h3_cast ⊢
          linarith only [hlt1, h3_cast]
        rw [div_le_div_iff₀ hΛfar_pos (by positivity)]
        have hmul := (div_le_iff₀ hr_pos).mp hdiv_le
        linarith only [hmul]
      have hr_le3 : r ≤ Real.sqrt (δmin / 4) * η₁ / (3 * shellTailConst n m * αmax + 1) :=
        hr_le_target.trans ((min_le_right _ _).trans (min_le_right _ _))
      have hden3_pos : 0 < 3 * shellTailConst n m * αmax + 1 := by positivity
      have hg_le_sqrt : ‖g ζ‖ ≤ Real.sqrt (δmin / 4) := by
        calc
          ‖g ζ‖ ≤ αmax * (2 * shellTailConst n m / (Λfar : ℝ)) :=
              hg_far_ub ζ hζ Λfar hΛfar_ge2 hall_far
          _ = (2 * shellTailConst n m * αmax) * (1 / (Λfar : ℝ)) := by ring
          _ ≤ (2 * shellTailConst n m * αmax) * ((3 * r) / (2 * η₁)) :=
              mul_le_mul_of_nonneg_left hinv_Λfar (by positivity)
          _ = (3 * shellTailConst n m * αmax) * r / η₁ := by ring
          _ ≤ ((3 * shellTailConst n m * αmax + 1) * r) / η₁ :=
              div_le_div_of_nonneg_right (by linarith only [hr_pos]) hη₁_pos.le
          _ ≤ (Real.sqrt (δmin / 4) * η₁) / η₁ :=
              div_le_div_of_nonneg_right ((le_div_iff₀' hden3_pos).mp hr_le3) hη₁_pos.le
          _ = Real.sqrt (δmin / 4) := mul_div_cancel_right₀ _ hη₁_pos.ne'
      have hg_sq_le : ‖g ζ‖ ^ 2 ≤ δmin / 4 := by
        calc
          ‖g ζ‖ ^ 2 ≤ (Real.sqrt (δmin / 4)) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hg_le_sqrt 2
          _ = δmin / 4 := Real.sq_sqrt (by positivity)
      constructor
      · refine lt_of_sq_lt_sq_of_pos hφ_pos ?_
        have hc2 := (abs_le.mp hcross_δ).2
        have hmin_le : δmin ≤ φ ζ ^ 2 - ‖f ζ‖ ^ 2 := hζMin_le hζ
        linarith only [hexpand, hc2, hg_sq_le, hmin_le, hδmin_pos]
      · have hc1 := (abs_le.mp hcross_θ).1
        have hnn_g : 0 ≤ ‖g ζ‖ ^ 2 := sq_nonneg _
        have hD_le : φ ζ ^ 2 - ‖f ζ‖ ^ 2 ≤ μ / 8 := hD_low
        linarith only [hexpand, hc1, hnn_g, hD_le, hθμ_le, h_comb, hμ_pos]
    · push Not at hD_low
      have hg_sq_16 : ‖g ζ‖ ^ 2 ≤ μ / 16 := by
        calc
          ‖g ζ‖ ^ 2 ≤ ((1 / 4 : ℝ) * Real.sqrt μ) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (hg_norm ζ (sphere_subset_closedBall hζ)) 2
          _ = μ / 16 := by
              rw [mul_pow, Real.sq_sqrt hμ_pos.le]
              ring
      have hlt_φ : ‖f ζ + g ζ‖ < φ ζ := by
        refine lt_of_sq_lt_sq_of_pos hφ_pos ?_
        have hc2 := (abs_le.mp hcross_θ).2
        have hD_gt : μ / 8 < φ ζ ^ 2 - ‖f ζ‖ ^ 2 := hD_low
        linarith only [hexpand, hc2, hg_sq_16, hD_gt, hθμ_le, hμ_pos]
      refine ⟨hlt_φ, ?_⟩
      by_cases hD_mid : D ζ ≤ μ / 2
      · have hc1 := (abs_le.mp hcross_θ).1
        have hnn_g : 0 ≤ ‖g ζ‖ ^ 2 := sq_nonneg _
        have hD_le : φ ζ ^ 2 - ‖f ζ‖ ^ 2 ≤ μ / 2 := hD_mid
        linarith only [hexpand, hc1, hnn_g, hD_le, hθμ_le, h_comb, hμ_pos]
      · push Not at hD_mid
        obtain ⟨ξ₀, hξ₀J, hdist₀⟩ := hJ_cov ζ hζ
        have hr_le_η : r ≤ η₁ := (hr_le_target.trans (min_le_left _ _)).trans
          (by linarith only [hη₁_pos])
        have hosc₀ := hD_osc ζ hζ ξ₀ (hJ_sp ξ₀ hξ₀J) (hdist₀.le.trans hr_le_η)
        have hD_ξ₀ : μ / 4 ≤ D ξ₀ := by
          have ho2 := (abs_le.mp hosc₀).2
          linarith only [hD_mid, ho2, hμ_pos]
        have hξ₀_act : ξ₀ ∈ Jact := Finset.mem_filter.mpr ⟨hξ₀J, hD_ξ₀⟩
        have hg_ge := hg_local_lb ζ hζ ξ₀ hξ₀_act hdist₀
        have hg_sq_ge : 2 * θ * μ ≤ ‖g ζ‖ ^ 2 := by
          calc
            2 * θ * μ = ((c₁ / (32 * Real.sqrt (K : ℝ) * C₂)) * Real.sqrt μ) ^ 2 := by
              rw [mul_pow, Real.sq_sqrt hμ_pos.le]
              dsimp [θ]
              ring
            _ ≤ ‖g ζ‖ ^ 2 := pow_le_pow_left₀ (by positivity) hg_ge 2
        have hc1 := (abs_le.mp hcross_θ).1
        have hD_ub : φ ζ ^ 2 - ‖f ζ‖ ^ 2 ≤ μ := hμ_ub ζ hζ
        linarith only [hexpand, hc1, hg_sq_ge, hD_ub, h_comb]
  exact ⟨g, differentiable_stepModMap F (2 * (2 * n + 2) * N) Jact col αOf ιOf,
    fun U hU z ↦ stepModMap_unitary_invariant hFG (2 * (2 * n + 2) * N) Jact col αOf ιOf hU z,
    fun ζ hζ ↦ (hfg_sphere ζ hζ).1,
    fun ζ hζ ↦ (hfg_sphere ζ hζ).2, hg_norm⟩

end OneStepModification

end PaperLib.ProperBallMap
