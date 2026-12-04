/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Basic

import PaperLib.Analysis.Complex.AngularDerivative
import Mathlib.Analysis.Complex.AbsMax

/-!
# Essentially Linear Fractional Self-Maps of the Unit Disk

Pure complex-analytic theory of Bourdon's essentially linear fractional holomorphic self-maps of
`Metric.ball (0 : ℂ) 1` under standard Lean axioms: internally tangent proper subdisks, boundary
cluster preimages, continuous boundary extensions of iterated derivatives, Bourdon's
second-derivative criterion for horodisk containment, benchmark witnesses, and the open
uniform-iteration conjecture.

## Main definitions

- `PaperLib.Complex.IsInternallyTangentSubdisk`: proper Euclidean subdisks internally tangent to
  `sphere (0 : ℂ) 1`.
- `PaperLib.Complex.boundaryClusterPreimage`: unit-circle points whose cluster set under `φ`
  contains a target boundary point.
- `PaperLib.Complex.HasContinuousIteratedDerivExt`, `PaperLib.Complex.HasContinuousDerivUpTo`,
  `PaperLib.Complex.boundaryIteratedDeriv`: continuous boundary extensions of iterated derivatives
  and their boundary limits.
- `PaperLib.Complex.IsEssentiallyLinearFractional`: Bourdon's class of essentially linear
  fractional holomorphic self-maps of `ball (0 : ℂ) 1`.
- `PaperLib.Complex.parabolicLinFrac`: canonical parabolic linear-fractional family on
  `ball (0 : ℂ) 1`.
- `PaperLib.Complex.EssentiallyLinearFractionalUCIConjecture`: open conjecture on uniform
  iteration convergence on `ball (0 : ℂ) 1`.

## Main results

- `PaperLib.Complex.mem_ball_one_sub_iff`, `PaperLib.Complex.mem_closedBall_one_sub_iff`:
  horodisk quadratic characterizations at `1`.
- `PaperLib.Complex.HasContinuousIteratedDerivExt.hasContinuousDerivUpTo`: downward inheritance
  of continuous boundary derivative extensions.
- `PaperLib.Complex.exists_norm_le_lt_one_of_dist_ge`: contact-point uniqueness and uniform
  interior norm bounds away from `1`.
- `PaperLib.Complex.exists_isInternallyTangentSubdisk_of_re_pos`,
  `PaperLib.Complex.isEssentiallyLinearFractional_of_contDiffAt_re_pos`: Bourdon's sufficient
  second-derivative criteria for horodisk containment and essential linear fractionality.
- `PaperLib.Complex.cayley_parabolicLinFrac`,
  `PaperLib.Complex.isEssentiallyLinearFractional_parabolicLinFrac`,
  `PaperLib.Complex.deriv_two_div_three_sub_one`,
  `PaperLib.Complex.iteratedDeriv_two_two_div_three_sub_one`,
  `PaperLib.Complex.isEssentiallyLinearFractional_two_div_three_sub`,
  `PaperLib.Complex.not_isEssentiallyLinearFractional_id`,
  `PaperLib.Complex.not_isEssentiallyLinearFractional_half_sq_add_half`: positive and negative
  benchmark witnesses.

## References

- P. S. Bourdon, *J. Operator Theory* 67 (2012), 537–560.
- P. S. Bourdon, *Components of linear-fractional composition operators*, J. Math. Anal. Appl.
  279 (2003), no. 1, 228–245, `doi:10.1016/s0022-247x(03)00004-0`.
- P. S. Bourdon, D. Levi, S. K. Narayan, and J. H. Shapiro, *Which linear-fractional composition
  operators are essentially normal?*, J. Math. Anal. Appl. 280 (2003), no. 1, 30–53,
  `doi:10.1016/s0022-247x(03)00005-2`.
- C. C. Cowen, *Linear fractional composition operators on H²*, Integral Equations Operator Theory
  11 (1988), `doi:10.1007/bf01272115`.
- B. D. MacCluer and J. H. Shapiro, *Angular Derivatives and Compact Composition Operators on the
  Hardy and Bergman Spaces*, Canad. J. Math. 38 (1986), `doi:10.4153/cjm-1986-043-4`.
- J. H. Shapiro, *Composition Operators and Classical Function Theory*, Springer, 1993,
  `doi:10.1007/978-1-4612-0887-7`.
-/

public section

open _root_.Complex Filter Metric Set Topology
open scoped ComplexConjugate

namespace PaperLib.Complex

/-! ### Section 1: Internally Tangent Proper Subdisks -/

section InternallyTangentSubdisk

/-- Proper Euclidean subdisk `U = ball ((1 - ρ) • η) ρ` (`ρ ∈ (0, 1)`) internally tangent to
`sphere (0 : ℂ) 1` at `η`. -/
def IsInternallyTangentSubdisk (U : Set ℂ) (η : ℂ) : Prop :=
  η ∈ sphere (0 : ℂ) 1 ∧ ∃ ρ ∈ Ioo (0 : ℝ) 1, U = ball ((1 - ρ : ℝ) • η) ρ

theorem isInternallyTangentSubdisk_def (U : Set ℂ) (η : ℂ) : IsInternallyTangentSubdisk U η ↔
    η ∈ sphere (0 : ℂ) 1 ∧ ∃ ρ ∈ Ioo (0 : ℝ) 1, U = ball ((1 - ρ : ℝ) • η) ρ := by rfl

@[grind =]
theorem isInternallyTangentSubdisk_iff {U : Set ℂ} {η : ℂ} : IsInternallyTangentSubdisk U η ↔
    η ∈ sphere (0 : ℂ) 1 ∧ ∃ ρ ∈ Ioo (0 : ℝ) 1, U = ball ((1 - ρ : ℝ) • η) ρ := by rfl

private lemma horodisk_poly_identity (ρ : ℝ) (w : ℂ) :
    ρ ^ 2 - ‖w - ((1 - ρ : ℝ) : ℂ)‖ ^ 2 = ρ * (1 - ‖w‖ ^ 2) - (1 - ρ) * ‖1 - w‖ ^ 2 := by
  simp only [Complex.sq_norm, Complex.normSq_apply, sub_re, sub_im, ofReal_re, ofReal_im, one_re,
    one_im]; ring

/-- Horodisk algebraic characterization for `ball ((1 - ρ : ℝ) : ℂ) ρ` (`0 < ρ`). -/
theorem mem_ball_one_sub_iff {ρ : ℝ} (hρ : 0 < ρ) {w : ℂ} :
    w ∈ ball ((1 - ρ : ℝ) : ℂ) ρ ↔ (1 - ρ) * ‖1 - w‖ ^ 2 < ρ * (1 - ‖w‖ ^ 2) := by
  rw [mem_ball, dist_eq_norm, ← sq_lt_sq₀ (norm_nonneg _) hρ.le]
  have hid := horodisk_poly_identity ρ w; constructor <;> intro h <;> linarith

/-- Horodisk algebraic characterization for `closedBall ((1 - ρ : ℝ) : ℂ) ρ` (`0 ≤ ρ`). -/
theorem mem_closedBall_one_sub_iff {ρ : ℝ} (hρ : 0 ≤ ρ) {w : ℂ} :
    w ∈ closedBall ((1 - ρ : ℝ) : ℂ) ρ ↔ (1 - ρ) * ‖1 - w‖ ^ 2 ≤ ρ * (1 - ‖w‖ ^ 2) := by
  rw [mem_closedBall, dist_eq_norm, ← sq_le_sq₀ (norm_nonneg _) hρ]
  have hid := horodisk_poly_identity ρ w; constructor <;> intro h <;> linarith

/-- Every internally tangent subdisk is contained in `ball (0 : ℂ) 1`. -/
theorem IsInternallyTangentSubdisk.subset_ball {U : Set ℂ} {η : ℂ}
    (h : IsInternallyTangentSubdisk U η) : U ⊆ ball 0 1 := by
  rcases h with ⟨hη, ρ, ⟨_, hρ1⟩, rfl⟩
  intro w hw; rw [mem_ball, dist_eq_norm] at hw; rw [mem_ball_zero_iff]
  have hc : ‖(1 - ρ : ℝ) • η‖ = 1 - ρ := by
    rw [norm_smul, Real.norm_of_nonneg (by linarith), mem_sphere_zero_iff_norm.mp hη, mul_one]
  calc ‖w‖ = ‖w - (1 - ρ : ℝ) • η + (1 - ρ : ℝ) • η‖ := by abel_nf
    _ ≤ ‖w - (1 - ρ : ℝ) • η‖ + ‖(1 - ρ : ℝ) • η‖ := norm_add_le _ _
    _ < 1 := by linarith

/-- Every internally tangent subdisk is a strict subset of `ball (0 : ℂ) 1`. -/
theorem IsInternallyTangentSubdisk.ssubset_ball {U : Set ℂ} {η : ℂ}
    (h : IsInternallyTangentSubdisk U η) : U ⊂ ball 0 1 := by
  refine ssubset_iff_subset_not_subset.mpr ⟨h.subset_ball, ?_⟩
  rcases h with ⟨hη, ρ, ⟨hρ0, hρ1⟩, rfl⟩
  have hη_norm : ‖η‖ = 1 := mem_sphere_zero_iff_norm.mp hη
  intro hsub
  have hw_out := mem_ball.mp (hsub (show -((ρ : ℝ) • η) ∈ ball (0 : ℂ) 1 by
    rw [mem_ball_zero_iff, norm_neg, norm_smul, Real.norm_of_nonneg hρ0.le, hη_norm, mul_one]
    exact hρ1))
  rw [dist_eq_norm, show -((ρ : ℝ) • η) - (1 - ρ : ℝ) • η = -η by
    rw [Complex.real_smul, Complex.real_smul]; push_cast; ring, norm_neg, hη_norm] at hw_out
  linarith

/-- The closure of an internally tangent subdisk meets `sphere (0 : ℂ) 1` solely at `η`. -/
theorem IsInternallyTangentSubdisk.closure_inter_sphere {U : Set ℂ} {η : ℂ}
    (h : IsInternallyTangentSubdisk U η) : closure U ∩ sphere 0 1 = {η} := by
  rcases h with ⟨hη, ρ, ⟨hρ0, hρ1⟩, rfl⟩
  have hη_norm : ‖η‖ = 1 := mem_sphere_zero_iff_norm.mp hη
  rw [closure_ball _ hρ0.ne']
  ext w; simp only [mem_inter_iff, mem_closedBall, dist_eq_norm, mem_sphere_zero_iff_norm,
    mem_singleton_iff]
  refine ⟨fun ⟨hw_cl, hw_norm⟩ ↦ ?_, ?_⟩
  · set u : ℂ := w * starRingEnd ℂ η
    have hconj : ‖starRingEnd ℂ η‖ = 1 := by simpa using hη_norm
    have hη_mul : η * starRingEnd ℂ η = 1 := by rw [mul_comm, Complex.conj_mul', hη_norm]; norm_num
    have hu_norm : ‖u‖ = 1 := by rw [norm_mul, hw_norm, hconj, mul_one]
    have hle := (mem_closedBall_one_sub_iff hρ0.le).mp (show u ∈ closedBall ((1 - ρ : ℝ) : ℂ) ρ by
      rwa [mem_closedBall, dist_eq_norm, show u - ((1 - ρ : ℝ) : ℂ) =
        (w - (1 - ρ : ℝ) • η) * starRingEnd ℂ η by
          rw [Complex.real_smul, sub_mul, mul_assoc, hη_mul, mul_one], norm_mul, hconj, mul_one])
    rw [hu_norm, one_pow, sub_self, mul_zero] at hle
    have hu1 : u = 1 := (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
      (le_antisymm (nonpos_of_mul_nonpos_right hle (by linarith)) (sq_nonneg _))))).symm
    calc w = w * (η * starRingEnd ℂ η) := by rw [hη_mul, mul_one]
      _ = u * η := by ring
      _ = η := by rw [hu1, one_mul]
  · rintro rfl; refine ⟨?_, hη_norm⟩
    rw [show w - (1 - ρ : ℝ) • w = (ρ : ℝ) • w by
      rw [Complex.real_smul, Complex.real_smul]; push_cast; ring,
      norm_smul, Real.norm_of_nonneg hρ0.le, hη_norm, mul_one]

end InternallyTangentSubdisk

/-! ### Section 2: Boundary Cluster Preimages and Continuous Derivative Extensions -/

section BoundaryClusterAndDerivatives

private lemma one_mem_closure_ball : (1 : ℂ) ∈ closure (ball (0 : ℂ) 1) := by
  rw [closure_ball (0 : ℂ) one_ne_zero]; simp

private lemma nhdsWithin_ball_neBot_of_mem_sphere {ζ : ℂ} (hζ : ζ ∈ sphere (0 : ℂ) 1) :
    (𝓝[ball (0 : ℂ) 1] ζ).NeBot := by
  rw [← mem_closure_iff_nhdsWithin_neBot, closure_ball (0 : ℂ) one_ne_zero]
  exact sphere_subset_closedBall hζ

private lemma differentiableOn_iteratedDeriv_ball {φ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ (ball 0 1)) :
    ∀ k : ℕ, DifferentiableOn ℂ (iteratedDeriv k φ) (ball 0 1)
  | 0 => by simpa using hφ
  | k + 1 => by
    rw [iteratedDeriv_succ]; exact (differentiableOn_iteratedDeriv_ball hφ k).deriv isOpen_ball

private lemma eqOn_iteratedDeriv_of_isOpen {φ ψ : ℂ → ℂ} {s : Set ℂ} (hs : IsOpen s)
    (h : EqOn φ ψ s) (k : ℕ) : EqOn (iteratedDeriv k φ) (iteratedDeriv k ψ) s :=
  (iteratedDerivWithin_of_isOpen hs).symm.trans
    ((iteratedDerivWithin_congr h).trans (iteratedDerivWithin_of_isOpen hs))

/-- Unit circle points `γ` at which `η` lies in the cluster set of `φ` along `𝓝[ball 0 1] γ`. -/
def boundaryClusterPreimage (φ : ℂ → ℂ) (η : ℂ) : Set ℂ :=
  {γ ∈ sphere 0 1 | MapClusterPt η (𝓝[ball 0 1] γ) φ}

theorem boundaryClusterPreimage_def (φ : ℂ → ℂ) (η : ℂ) :
    boundaryClusterPreimage φ η = {γ ∈ sphere 0 1 | MapClusterPt η (𝓝[ball 0 1] γ) φ} := by rfl

@[simp, grind =]
theorem mem_boundaryClusterPreimage_iff {φ : ℂ → ℂ} {η γ : ℂ} :
    γ ∈ boundaryClusterPreimage φ η ↔ γ ∈ sphere 0 1 ∧ MapClusterPt η (𝓝[ball 0 1] γ) φ := by rfl

/-- Every element of `boundaryClusterPreimage φ η` lies on `sphere (0 : ℂ) 1`. -/
theorem boundaryClusterPreimage_subset_sphere (φ : ℂ → ℂ) (η : ℂ) :
    boundaryClusterPreimage φ η ⊆ sphere 0 1 := fun _ hγ ↦ hγ.1

/-- `boundaryClusterPreimage` depends only on the values of `φ` on `ball (0 : ℂ) 1`. -/
theorem boundaryClusterPreimage_congr {φ ψ : ℂ → ℂ} (h : EqOn φ ψ (ball 0 1)) (η : ℂ) :
    boundaryClusterPreimage φ η = boundaryClusterPreimage ψ η := by
  ext γ; simp only [mem_boundaryClusterPreimage_iff]
  exact and_congr_right' (eventuallyEq_nhdsWithin_of_eqOn h).mapClusterPt_iff

/-- Sequential characterization of `PaperLib.Complex.boundaryClusterPreimage`. -/
theorem mem_boundaryClusterPreimage_iff_exists_seq {φ : ℂ → ℂ} {η γ : ℂ} :
    γ ∈ boundaryClusterPreimage φ η ↔ γ ∈ sphere 0 1 ∧
      ∃ z : ℕ → ℂ, (∀ n, z n ∈ ball 0 1) ∧ Tendsto z atTop (𝓝 γ) ∧ Tendsto (φ ∘ z) atTop (𝓝 η) := by
  rw [mem_boundaryClusterPreimage_iff]
  refine and_congr_right fun _ ↦ ⟨fun hcl ↦ ?_, fun ⟨z, hz_mem, hz_lim, hφ_lim⟩ ↦
    hφ_lim.mapClusterPt.of_comp
      (tendsto_nhdsWithin_iff.mpr ⟨hz_lim, Eventually.of_forall hz_mem⟩)⟩
  obtain ⟨w, hw_φ, hw_z⟩ := hcl.exists_seq_tendsto
  obtain ⟨N, hN⟩ := eventually_atTop.mp (tendsto_nhdsWithin_iff.mp hw_z).2
  exact ⟨fun n ↦ w (n + N), fun n ↦ hN (n + N) (Nat.le_add_left N n),
    (tendsto_nhdsWithin_iff.mp hw_z).1.comp (tendsto_add_atTop_nat N),
    hw_φ.comp (tendsto_add_atTop_nat N)⟩

/-- For `φ` continuous on `closedBall (0 : ℂ) 1`, `boundaryClusterPreimage φ η` equals
`{γ ∈ sphere (0 : ℂ) 1 | φ γ = η}`. -/
@[simp]
theorem boundaryClusterPreimage_eq_of_continuousOn {φ : ℂ → ℂ}
    (hφ : ContinuousOn φ (closedBall 0 1)) (η : ℂ) :
    boundaryClusterPreimage φ η = {γ ∈ sphere 0 1 | φ γ = η} := by
  ext γ; simp only [mem_boundaryClusterPreimage_iff, Set.mem_ofPred_eq]
  refine and_congr_right fun hγ ↦ ?_
  have hne : (𝓝[ball (0 : ℂ) 1] γ).NeBot := nhdsWithin_ball_neBot_of_mem_sphere hγ
  have htend : Tendsto φ (𝓝[ball 0 1] γ) (𝓝 (φ γ)) :=
    (hφ γ (sphere_subset_closedBall hγ)).mono ball_subset_closedBall
  exact ⟨fun hcl ↦ (eq_of_nhds_neBot (hcl.clusterPt.mono htend)).symm,
    fun h ↦ h ▸ htend.mapClusterPt⟩

/-- `iteratedDeriv k φ` extends continuously from `ball (0 : ℂ) 1` to `insert ζ (ball 0 1)`. -/
def HasContinuousIteratedDerivExt (k : ℕ) (ζ : ℂ) (φ : ℂ → ℂ) : Prop :=
  ∃ g : ℂ → ℂ, ContinuousOn g (insert ζ (ball 0 1)) ∧ EqOn g (iteratedDeriv k φ) (ball 0 1)

theorem hasContinuousIteratedDerivExt_def (k : ℕ) (ζ : ℂ) (φ : ℂ → ℂ) :
    HasContinuousIteratedDerivExt k ζ φ ↔ ∃ g : ℂ → ℂ,
      ContinuousOn g (insert ζ (ball 0 1)) ∧ EqOn g (iteratedDeriv k φ) (ball 0 1) := by rfl

@[grind =]
theorem hasContinuousIteratedDerivExt_iff {k : ℕ} {ζ : ℂ} {φ : ℂ → ℂ} :
    HasContinuousIteratedDerivExt k ζ φ ↔ ∃ g : ℂ → ℂ,
      ContinuousOn g (insert ζ (ball 0 1)) ∧ EqOn g (iteratedDeriv k φ) (ball 0 1) := by rfl

/-- `HasContinuousIteratedDerivExt` depends only on the values of `φ` on `ball (0 : ℂ) 1`. -/
theorem HasContinuousIteratedDerivExt.congr {k : ℕ} {ζ : ℂ} {φ ψ : ℂ → ℂ}
    (h : HasContinuousIteratedDerivExt k ζ φ) (hfg : EqOn φ ψ (ball 0 1)) :
    HasContinuousIteratedDerivExt k ζ ψ := by
  rcases h with ⟨g, hg_cont, hg_eq⟩
  exact ⟨g, hg_cont, hg_eq.trans (eqOn_iteratedDeriv_of_isOpen isOpen_ball hfg k)⟩

/-- Iterated derivatives of `φ` up to order `k` extend continuously to `insert ζ (ball 0 1)`. -/
def HasContinuousDerivUpTo (k : ℕ) (ζ : ℂ) (φ : ℂ → ℂ) : Prop :=
  ∀ j ≤ k, HasContinuousIteratedDerivExt j ζ φ

theorem hasContinuousDerivUpTo_def (k : ℕ) (ζ : ℂ) (φ : ℂ → ℂ) :
    HasContinuousDerivUpTo k ζ φ ↔ ∀ j ≤ k, HasContinuousIteratedDerivExt j ζ φ := by rfl

@[grind =]
theorem hasContinuousDerivUpTo_iff {k : ℕ} {ζ : ℂ} {φ : ℂ → ℂ} :
    HasContinuousDerivUpTo k ζ φ ↔ ∀ j ≤ k, HasContinuousIteratedDerivExt j ζ φ := by rfl

/-- Monotonicity of `HasContinuousDerivUpTo` in the differentiation order. -/
theorem HasContinuousDerivUpTo.mono {j k : ℕ} {ζ : ℂ} {φ : ℂ → ℂ}
    (h : HasContinuousDerivUpTo k ζ φ) (hjk : j ≤ k) : HasContinuousDerivUpTo j ζ φ :=
  fun i hi ↦ h i (hi.trans hjk)

/-- Boundary limit of `iteratedDeriv k φ` along `𝓝[ball (0 : ℂ) 1] ζ`. -/
noncomputable def boundaryIteratedDeriv (k : ℕ) (φ : ℂ → ℂ) (ζ : ℂ) : ℂ :=
  limUnder (𝓝[ball 0 1] ζ) (iteratedDeriv k φ)

theorem boundaryIteratedDeriv_def (k : ℕ) (φ : ℂ → ℂ) (ζ : ℂ) :
    boundaryIteratedDeriv k φ ζ = limUnder (𝓝[ball 0 1] ζ) (iteratedDeriv k φ) := by rfl

/-- For `φ` holomorphic on `ball (0 : ℂ) 1` and `ζ ∈ sphere (0 : ℂ) 1`, continuous extension of
`iteratedDeriv k φ` to `ζ` is equivalent to convergence along `𝓝[ball (0 : ℂ) 1] ζ`. -/
theorem hasContinuousIteratedDerivExt_iff_exists_tendsto {k : ℕ} {ζ : ℂ} {φ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ (ball 0 1)) (hζ : ζ ∈ sphere 0 1) :
    HasContinuousIteratedDerivExt k ζ φ ↔
      ∃ L : ℂ, Tendsto (iteratedDeriv k φ) (𝓝[ball 0 1] ζ) (𝓝 L) := by
  have hζ_not_ball : ζ ∉ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, mem_sphere_zero_iff_norm.mp hζ]; exact lt_irrefl 1
  refine ⟨fun ⟨g, hg_cont, hg_eq⟩ ↦ ⟨g ζ, ((hg_cont ζ (mem_insert ζ _)).mono
    (subset_insert ζ _)).congr' (eventuallyEq_nhdsWithin_of_eqOn hg_eq)⟩, fun ⟨L, hL⟩ ↦ ?_⟩
  classical
  refine ⟨Function.update (iteratedDeriv k φ) ζ L, fun z hz ↦ ?_, fun z hz ↦
    Function.update_of_ne (fun h_eq ↦ hζ_not_ball (by rwa [← h_eq])) L (iteratedDeriv k φ)⟩
  rcases eq_or_ne z ζ with rfl | hne
  · rw [continuousWithinAt_insert_self, ContinuousWithinAt, Function.update_self]
    exact hL.congr' (eventually_nhdsWithin_of_forall fun w hw ↦
      (Function.update_of_ne (fun h_eq : w = z ↦ hζ_not_ball (by rwa [← h_eq])) L
        (iteratedDeriv k φ)).symm)
  · refine (((differentiableOn_iteratedDeriv_ball hφ k).continuousOn.continuousAt
        (isOpen_ball.mem_nhds (hz.resolve_left hne))).congr ?_).continuousWithinAt
    filter_upwards [isOpen_compl_singleton.mem_nhds hne] with w hw
    exact (Function.update_of_ne (mem_compl_singleton_iff.mp hw) L (iteratedDeriv k φ)).symm

/-- When `HasContinuousIteratedDerivExt k ζ φ` holds at `ζ ∈ closure (ball (0 : ℂ) 1)`,
`iteratedDeriv k φ` tends to `boundaryIteratedDeriv k φ ζ` along `𝓝[ball (0 : ℂ) 1] ζ`. -/
theorem HasContinuousIteratedDerivExt.tendsto_boundaryIteratedDeriv {k : ℕ} {ζ : ℂ} {φ : ℂ → ℂ}
    (h : HasContinuousIteratedDerivExt k ζ φ) (hζ : ζ ∈ closure (ball 0 1)) :
    Tendsto (iteratedDeriv k φ) (𝓝[ball 0 1] ζ) (𝓝 (boundaryIteratedDeriv k φ ζ)) := by
  rcases h with ⟨g, hg_cont, hg_eq⟩
  have hne : (𝓝[ball (0 : ℂ) 1] ζ).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hζ
  have hL : Tendsto (iteratedDeriv k φ) (𝓝[ball 0 1] ζ) (𝓝 (g ζ)) :=
    ((hg_cont ζ (mem_insert ζ _)).mono (subset_insert ζ _)).congr'
      (eventuallyEq_nhdsWithin_of_eqOn hg_eq)
  rwa [boundaryIteratedDeriv_def, hL.limUnder_eq]

private lemma hasContinuousIteratedDerivExt_of_succ {m : ℕ} {ζ : ℂ} {φ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ (ball 0 1)) (hζ : ζ ∈ sphere 0 1)
    (hm : HasContinuousIteratedDerivExt (m + 1) ζ φ) : HasContinuousIteratedDerivExt m ζ φ := by
  obtain ⟨L, hL⟩ := (hasContinuousIteratedDerivExt_iff_exists_tendsto hφ hζ).mp hm
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhdsWithin_iff.mp
    (hL (isOpen_lt continuous_norm continuous_const |>.mem_nhds (lt_add_one ‖L‖)))
  set S : Set ℂ := ball 0 1 ∩ ball ζ δ
  set C : ℝ := ‖L‖ + 1
  have hC0 : C ≠ 0 := by positivity
  have hS_conv : Convex ℝ S := (convex_ball 0 1).inter (convex_ball ζ δ)
  have hf_diff : ∀ z ∈ S, DifferentiableAt ℂ (iteratedDeriv m φ) z := fun z hz ↦
    (differentiableOn_iteratedDeriv_ball hφ m).differentiableAt (isOpen_ball.mem_nhds hz.1)
  have hf_bound : ∀ z ∈ S, ‖deriv (iteratedDeriv m φ) z‖ ≤ C := fun z hz ↦ by
    rw [← iteratedDeriv_succ]; exact (hsub ⟨hz.2, hz.1⟩).le
  have hnhds_eq : 𝓝[S] ζ = 𝓝[ball 0 1] ζ :=
    nhdsWithin_inter_of_mem' (nhdsWithin_le_nhds (ball_mem_nhds ζ hδ))
  have hne : (𝓝[S] ζ).NeBot := hnhds_eq.symm ▸ nhdsWithin_ball_neBot_of_mem_sphere hζ
  have hcauchy : Cauchy (map (iteratedDeriv m φ) (𝓝[S] ζ)) := by
    refine Metric.cauchy_iff.mpr ⟨map_neBot, fun ε hε ↦ ?_⟩
    set r : ℝ := ε / (2 * C)
    refine ⟨iteratedDeriv m φ '' (S ∩ ball ζ r), image_mem_map
      (inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (ball_mem_nhds ζ (div_pos hε
        (by positivity))))), ?_⟩
    rintro _ ⟨x, ⟨hxS, hxr⟩, rfl⟩ _ ⟨y, ⟨hyS, hyr⟩, rfl⟩
    have hxy : ‖x - y‖ < 2 * r := by
      rw [← dist_eq_norm]; linarith [dist_triangle_right x y ζ, mem_ball.mp hxr, mem_ball.mp hyr]
    rw [dist_eq_norm]
    calc ‖iteratedDeriv m φ x - iteratedDeriv m φ y‖
        ≤ C * ‖x - y‖ := hS_conv.norm_image_sub_le_of_norm_deriv_le hf_diff hf_bound hyS hxS
      _ < C * (2 * r) := mul_lt_mul_of_pos_left hxy (by positivity)
      _ = ε := by simp only [r]; field_simp [hC0]
  obtain ⟨M, hM⟩ := cauchy_iff_exists_le_nhds.mp hcauchy
  exact (hasContinuousIteratedDerivExt_iff_exists_tendsto hφ hζ).mpr ⟨M, hnhds_eq ▸ hM⟩

private lemma hasContinuousIteratedDerivExt_of_add {j : ℕ} {ζ : ℂ} {φ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ (ball 0 1)) (hζ : ζ ∈ sphere 0 1) :
    ∀ d : ℕ, HasContinuousIteratedDerivExt (j + d) ζ φ → HasContinuousIteratedDerivExt j ζ φ
  | 0, h => by simpa using h
  | d + 1, h =>
    hasContinuousIteratedDerivExt_of_add hφ hζ d (hasContinuousIteratedDerivExt_of_succ hφ hζ h)

/-- **Downward inheritance**: if `φ` is holomorphic on `ball (0 : ℂ) 1` and `iteratedDeriv k φ`
extends continuously to `ζ ∈ sphere (0 : ℂ) 1`, then `HasContinuousDerivUpTo k ζ φ` holds. -/
theorem HasContinuousIteratedDerivExt.hasContinuousDerivUpTo {k : ℕ} {ζ : ℂ} {φ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ (ball 0 1)) (hζ : ζ ∈ sphere 0 1)
    (hk : HasContinuousIteratedDerivExt k ζ φ) : HasContinuousDerivUpTo k ζ φ := fun j hj ↦ by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hj
  exact hasContinuousIteratedDerivExt_of_add hφ hζ d (hd ▸ hk)

private lemma continuousAt_iteratedDeriv_of_contDiffAt {j k : ℕ} {ζ : ℂ} {φ : ℂ → ℂ}
    (hc : ContDiffAt ℂ k φ ζ) (hj : j ≤ k) : ContinuousAt (iteratedDeriv j φ) ζ := by
  obtain ⟨U, hU_nhds, hU_cd⟩ := hc.contDiffOn (m := k) le_rfl (by simp)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU_nhds
  exact (((hU_cd.mono hball).continuousOn_iteratedDerivWithin (Nat.cast_le.mpr hj)
    isOpen_ball.uniqueDiffOn).congr (iteratedDerivWithin_of_isOpen isOpen_ball).symm).continuousAt
    (ball_mem_nhds ζ hε)

/-- Smooth specialization: if `φ` is holomorphic on `ball (0 : ℂ) 1` and `C^k` at `ζ`, then
`HasContinuousDerivUpTo k ζ φ` holds. -/
theorem HasContinuousDerivUpTo.of_contDiffAt {k : ℕ} {ζ : ℂ} {φ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ (ball 0 1)) (hc : ContDiffAt ℂ k φ ζ) :
    HasContinuousDerivUpTo k ζ φ := fun j hj ↦ ⟨iteratedDeriv j φ, fun z hz ↦ by
  rcases hz with rfl | h
  · exact (continuousAt_iteratedDeriv_of_contDiffAt hc hj).continuousWithinAt
  · exact ((differentiableOn_iteratedDeriv_ball hφ j).continuousOn.continuousAt
      (isOpen_ball.mem_nhds h)).continuousWithinAt, eqOn_refl _ _⟩

/-- If `φ` is `C^k` at `ζ ∈ closure (ball (0 : ℂ) 1)`, then `boundaryIteratedDeriv j φ ζ` equals
`iteratedDeriv j φ ζ` for all `j ≤ k`. -/
theorem boundaryIteratedDeriv_eq_of_contDiffAt {j k : ℕ} {ζ : ℂ} {φ : ℂ → ℂ}
    (hc : ContDiffAt ℂ k φ ζ) (hζ : ζ ∈ closure (ball 0 1)) (hj : j ≤ k) :
    boundaryIteratedDeriv j φ ζ = iteratedDeriv j φ ζ := by
  have hne : (𝓝[ball (0 : ℂ) 1] ζ).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hζ
  rw [boundaryIteratedDeriv_def, ((continuousAt_iteratedDeriv_of_contDiffAt hc hj).tendsto.mono_left
    nhdsWithin_le_nhds).limUnder_eq]

/-- Zeroth boundary iterated derivative for `φ` of class `C^k` at `ζ ∈ closure (ball (0 : ℂ) 1)`. -/
theorem boundaryIteratedDeriv_zero_of_contDiffAt {k : ℕ} {ζ : ℂ} {φ : ℂ → ℂ}
    (hc : ContDiffAt ℂ k φ ζ) (hζ : ζ ∈ closure (ball 0 1)) :
    boundaryIteratedDeriv 0 φ ζ = φ ζ := by
  simpa using boundaryIteratedDeriv_eq_of_contDiffAt hc hζ (Nat.zero_le k)

/-- First boundary iterated derivative for `φ` of class `C^k` (`1 ≤ k`) at
`ζ ∈ closure (ball (0 : ℂ) 1)`. -/
theorem boundaryIteratedDeriv_one_of_contDiffAt {k : ℕ} {ζ : ℂ} {φ : ℂ → ℂ}
    (hc : ContDiffAt ℂ k φ ζ) (hζ : ζ ∈ closure (ball 0 1)) (hk : 1 ≤ k) :
    boundaryIteratedDeriv 1 φ ζ = deriv φ ζ := by
  simpa using boundaryIteratedDeriv_eq_of_contDiffAt hc hζ hk

/-- Second boundary iterated derivative for `φ` of class `C^k` (`2 ≤ k`) at
`ζ ∈ closure (ball (0 : ℂ) 1)`. -/
theorem boundaryIteratedDeriv_two_of_contDiffAt {k : ℕ} {ζ : ℂ} {φ : ℂ → ℂ}
    (hc : ContDiffAt ℂ k φ ζ) (hζ : ζ ∈ closure (ball 0 1)) (hk : 2 ≤ k) :
    boundaryIteratedDeriv 2 φ ζ = iteratedDeriv 2 φ ζ :=
  boundaryIteratedDeriv_eq_of_contDiffAt hc hζ hk

end BoundaryClusterAndDerivatives

/-! ### Section 3: Essentially Linear Fractional Maps -/

section EssentiallyLinearFractional

/-- Bourdon's **essentially linear fractional** holomorphic self-maps of `ball (0 : ℂ) 1`. -/
def IsEssentiallyLinearFractional (φ : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ φ (ball 0 1) ∧ MapsTo φ (ball 0 1) (ball 0 1) ∧
    ∃ η ∈ sphere 0 1, (∃ U : Set ℂ, IsInternallyTangentSubdisk U η ∧ MapsTo φ (ball 0 1) U) ∧
      ∃ ζ ∈ sphere 0 1, boundaryClusterPreimage φ η = {ζ} ∧ HasContinuousIteratedDerivExt 3 ζ φ

theorem isEssentiallyLinearFractional_def (φ : ℂ → ℂ) : IsEssentiallyLinearFractional φ ↔
    DifferentiableOn ℂ φ (ball 0 1) ∧ MapsTo φ (ball 0 1) (ball 0 1) ∧
      ∃ η ∈ sphere 0 1, (∃ U : Set ℂ, IsInternallyTangentSubdisk U η ∧ MapsTo φ (ball 0 1) U) ∧
        ∃ ζ ∈ sphere 0 1, boundaryClusterPreimage φ η = {ζ} ∧
          HasContinuousIteratedDerivExt 3 ζ φ := by rfl

@[grind =]
theorem isEssentiallyLinearFractional_iff {φ : ℂ → ℂ} : IsEssentiallyLinearFractional φ ↔
    DifferentiableOn ℂ φ (ball 0 1) ∧ MapsTo φ (ball 0 1) (ball 0 1) ∧
      ∃ η ∈ sphere 0 1, (∃ U : Set ℂ, IsInternallyTangentSubdisk U η ∧ MapsTo φ (ball 0 1) U) ∧
        ∃ ζ ∈ sphere 0 1, boundaryClusterPreimage φ η = {ζ} ∧
          HasContinuousIteratedDerivExt 3 ζ φ := by rfl

/-- An essentially linear fractional map is holomorphic on `ball (0 : ℂ) 1`. -/
theorem IsEssentiallyLinearFractional.differentiableOn {φ : ℂ → ℂ}
    (hφ : IsEssentiallyLinearFractional φ) : DifferentiableOn ℂ φ (ball 0 1) := hφ.1

/-- An essentially linear fractional map sends `ball (0 : ℂ) 1` into `ball (0 : ℂ) 1`. -/
theorem IsEssentiallyLinearFractional.mapsTo {φ : ℂ → ℂ}
    (hφ : IsEssentiallyLinearFractional φ) : MapsTo φ (ball 0 1) (ball 0 1) := hφ.2.1

/-- `IsEssentiallyLinearFractional` depends only on the values of `φ` on `ball (0 : ℂ) 1`. -/
theorem IsEssentiallyLinearFractional.congr {φ ψ : ℂ → ℂ}
    (hφ : IsEssentiallyLinearFractional φ) (h : EqOn φ ψ (ball 0 1)) :
    IsEssentiallyLinearFractional ψ := by
  rcases hφ with ⟨hdiff, hmaps, η, hη, ⟨U, hU, hU_maps⟩, ζ, hζ, hpre, hderiv3⟩
  exact ⟨hdiff.congr h.symm, hmaps.congr h, η, hη, ⟨U, hU, hU_maps.congr h⟩, ζ, hζ,
    boundaryClusterPreimage_congr h η ▸ hpre, hderiv3.congr h⟩

private lemma contact_eq_one_of_tendsto_one {φ : ℂ → ℂ}
    (hφ : IsEssentiallyLinearFractional φ) (hlim : Tendsto φ (𝓝[ball 0 1] 1) (𝓝 1)) :
    (∃ U : Set ℂ, IsInternallyTangentSubdisk U 1 ∧ MapsTo φ (ball 0 1) U) ∧
      boundaryClusterPreimage φ 1 = {1} ∧ HasContinuousDerivUpTo 3 1 φ := by
  rcases hφ with ⟨hdiff, _, η, _, ⟨U, hU, hU_maps⟩, ζ, _, hpre, hderiv3⟩
  have h1_sp : (1 : ℂ) ∈ sphere 0 1 := by simp
  have hne : (𝓝[ball (0 : ℂ) 1] (1 : ℂ)).NeBot := nhdsWithin_ball_neBot_of_mem_sphere h1_sp
  have h1_clU : (1 : ℂ) ∈ closure U := isClosed_closure.mem_of_tendsto hlim
    (eventually_nhdsWithin_of_forall fun _ hz ↦ subset_closure (hU_maps hz))
  have hη1 : η = 1 := (mem_singleton_iff.mp (hU.closure_inter_sphere ▸ ⟨h1_clU, h1_sp⟩)).symm
  subst hη1
  have hζ1 : ζ = 1 := (mem_singleton_iff.mp
    (hpre ▸ (⟨h1_sp, hlim.mapClusterPt⟩ : (1 : ℂ) ∈ boundaryClusterPreimage φ 1))).symm
  subst hζ1
  exact ⟨⟨U, hU, hU_maps⟩, hpre, hderiv3.hasContinuousDerivUpTo hdiff h1_sp⟩

/-- If `IsEssentiallyLinearFractional φ` and `φ z → 1` along `𝓝[ball 0 1] 1`, then `φ` maps
`ball (0 : ℂ) 1` into a proper subdisk internally tangent at `1`. -/
theorem IsEssentiallyLinearFractional.exists_isInternallyTangentSubdisk_one {φ : ℂ → ℂ}
    (hφ : IsEssentiallyLinearFractional φ) (hlim : Tendsto φ (𝓝[ball 0 1] 1) (𝓝 1)) :
    ∃ U : Set ℂ, IsInternallyTangentSubdisk U 1 ∧ MapsTo φ (ball 0 1) U :=
  (contact_eq_one_of_tendsto_one hφ hlim).1

/-- If `IsEssentiallyLinearFractional φ` and `φ z → 1` along `𝓝[ball 0 1] 1`, then
`boundaryClusterPreimage φ 1 = {1}`. -/
theorem IsEssentiallyLinearFractional.boundaryClusterPreimage_one_eq {φ : ℂ → ℂ}
    (hφ : IsEssentiallyLinearFractional φ) (hlim : Tendsto φ (𝓝[ball 0 1] 1) (𝓝 1)) :
    boundaryClusterPreimage φ 1 = {1} := (contact_eq_one_of_tendsto_one hφ hlim).2.1

/-- If `IsEssentiallyLinearFractional φ` and `φ z → 1` along `𝓝[ball 0 1] 1`, then
`HasContinuousDerivUpTo 3 1 φ` holds. -/
theorem IsEssentiallyLinearFractional.hasContinuousDerivUpTo_three_one {φ : ℂ → ℂ}
    (hφ : IsEssentiallyLinearFractional φ) (hlim : Tendsto φ (𝓝[ball 0 1] 1) (𝓝 1)) :
    HasContinuousDerivUpTo 3 1 φ := (contact_eq_one_of_tendsto_one hφ hlim).2.2

/-- **Uniform interior away-from-`1` norm bound**: if `IsEssentiallyLinearFractional φ` and
`φ z → 1` along `𝓝[ball (0 : ℂ) 1] 1`, then for every `δ > 0`, `‖φ z‖` is uniformly bounded strictly
below `1` on `{z ∈ ball (0 : ℂ) 1 | δ ≤ ‖z - 1‖}`. -/
theorem exists_norm_le_lt_one_of_dist_ge {φ : ℂ → ℂ} (hφ : IsEssentiallyLinearFractional φ)
    (hlim : Tendsto φ (𝓝[ball 0 1] 1) (𝓝 1)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ R < (1 : ℝ), 0 ≤ R ∧ ∀ z ∈ ball 0 1, δ ≤ ‖z - 1‖ → ‖φ z‖ ≤ R := by
  obtain ⟨⟨U, hU, hU_maps⟩, hpre, _⟩ := contact_eq_one_of_tendsto_one hφ hlim
  by_contra! hcontra
  choose z hz_ball hz_dist hz_norm using fun n : ℕ ↦
    hcontra (1 - 1 / ((n : ℝ) + 2)) (sub_lt_self 1 (by positivity))
      (sub_nonneg.mpr (div_le_one_of_le₀ (by linarith) (by positivity)))
  obtain ⟨⟨γ, η₀⟩, ⟨hγ_cl, hη₀_cl⟩, k, hk_mono, hk_lim⟩ :=
    ((isCompact_closedBall (0 : ℂ) 1).prod
      (isBounded_ball.subset hU.subset_ball).isCompact_closure).tendsto_subseq
      (x := fun n ↦ (z n, φ (z n))) fun n ↦
        ⟨ball_subset_closedBall (hz_ball n), subset_closure (hU_maps (hz_ball n))⟩
  have hz_lim : Tendsto (z ∘ k) atTop (𝓝 γ) := (continuous_fst.tendsto (γ, η₀)).comp hk_lim
  have hφ_lim : Tendsto (φ ∘ z ∘ k) atTop (𝓝 η₀) := (continuous_snd.tendsto (γ, η₀)).comp hk_lim
  have hη₀_le : ‖η₀‖ ≤ 1 := le_of_tendsto hφ_lim.norm
    (Eventually.of_forall fun m ↦ (mem_ball_zero_iff.mp (hφ.mapsTo (hz_ball (k m)))).le)
  have hlow_lim : Tendsto (fun m : ℕ ↦ 1 - 1 / ((k m : ℝ) + 2)) atTop (𝓝 1) := by
    simpa only [sub_zero, Function.comp_apply] using (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
        (((tendsto_natCast_atTop_atTop (R := ℝ)).comp hk_mono.tendsto_atTop).atTop_add
          (tendsto_const_nhds (x := (2 : ℝ)))))
  have hη₀_ge : 1 ≤ ‖η₀‖ :=
    le_of_tendsto_of_tendsto hlow_lim hφ_lim.norm (Eventually.of_forall fun m ↦ (hz_norm (k m)).le)
  have hη₀_one : η₀ = 1 := mem_singleton_iff.mp
    (hU.closure_inter_sphere ▸ ⟨hη₀_cl, mem_sphere_zero_iff_norm.mpr (le_antisymm hη₀_le hη₀_ge)⟩)
  subst hη₀_one
  have hγ_not_ball : γ ∉ ball (0 : ℂ) 1 := fun hγ_ball ↦
    (mem_ball_zero_iff.mp (hφ.mapsTo hγ_ball)).ne (by
      rw [tendsto_nhds_unique ((hφ.differentiableOn.continuousOn.continuousAt
        (isOpen_ball.mem_nhds hγ_ball)).tendsto.comp hz_lim) hφ_lim, norm_one])
  have hγ_sp : γ ∈ sphere (0 : ℂ) 1 := mem_sphere_zero_iff_norm.mpr
    (le_antisymm (mem_closedBall_zero_iff.mp hγ_cl)
      (not_lt.mp (mt mem_ball_zero_iff.mpr hγ_not_ball)))
  have hγ_one : γ = 1 := mem_singleton_iff.mp (hpre ▸ mem_boundaryClusterPreimage_iff_exists_seq.mpr
    ⟨hγ_sp, z ∘ k, fun m ↦ hz_ball (k m), hz_lim, hφ_lim⟩)
  subst hγ_one
  have hdist_zero : Tendsto (fun m ↦ ‖z (k m) - 1‖) atTop (𝓝 0) := by
    simpa using (hz_lim.sub_const (1 : ℂ)).norm
  linarith [ge_of_tendsto hdist_zero (Eventually.of_forall fun m ↦ hz_dist (k m))]

end EssentiallyLinearFractional

/-! ### Section 4: Sufficient Second-Derivative Criterion for Internal Tangency -/

section BourdonSubdiskCriterion

private lemma norm_sub_quad_le_mul_sq {φ : ℂ → ℂ} (hφ : DifferentiableOn ℂ φ (ball 0 1))
    (hcont : ContinuousOn φ (closedBall 0 1))
    (hderiv2 : HasContinuousDerivUpTo 2 1 φ) (hone : φ 1 = 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ z ∈ closedBall 0 1, ‖z - 1‖ < δ →
      ‖φ z - (1 + boundaryIteratedDeriv 1 φ 1 * (z - 1) +
        (boundaryIteratedDeriv 2 φ 1 / 2) * (z - 1) ^ 2)‖ ≤ ε * ‖z - 1‖ ^ 2 := by
  set c₁ : ℂ := boundaryIteratedDeriv 1 φ 1
  set c₂ : ℂ := boundaryIteratedDeriv 2 φ 1
  have hc₁ : Tendsto (deriv φ) (𝓝[ball 0 1] 1) (𝓝 c₁) := by
    simpa using (hderiv2 1 (by omega)).tendsto_boundaryIteratedDeriv one_mem_closure_ball
  have hc₂ : Tendsto (deriv (deriv φ)) (𝓝[ball 0 1] 1) (𝓝 c₂) := by
    have h2 := (hderiv2 2 le_rfl).tendsto_boundaryIteratedDeriv one_mem_closure_ball
    rwa [show iteratedDeriv 2 φ = iteratedDeriv (1 + 1) φ from rfl,
      iteratedDeriv_succ, iteratedDeriv_one] at h2
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhdsWithin_iff.mp
    (hc₂ (isOpen_lt (continuous_id.sub continuous_const).norm continuous_const |>.mem_nhds
      (show ‖c₂ - c₂‖ < ε by simpa using hε)))
  refine ⟨δ, hδ, fun z hz_cl hz_dist ↦ ?_⟩
  set S : Set ℂ := ball 0 1 ∩ ball 1 δ
  have hS_conv : Convex ℝ S := (convex_ball 0 1).inter (convex_ball 1 δ)
  let ψ : ℂ → ℂ := fun w ↦ φ w - (c₁ * (w - 1) + (c₂ / 2) * (w - 1) ^ 2)
  let ψ' : ℂ → ℂ := fun w ↦ deriv φ w - (c₁ + c₂ * (w - 1))
  have hψ_cont : ContinuousOn ψ (closedBall 0 1) := hcont.sub
    (by fun_prop : Continuous fun w : ℂ ↦ c₁ * (w - 1) + (c₂ / 2) * (w - 1) ^ 2).continuousOn
  have hψ_deriv : ∀ w ∈ ball (0 : ℂ) 1, HasDerivAt ψ (ψ' w) w := fun w hw ↦ by
    convert ((hφ.differentiableAt (isOpen_ball.mem_nhds hw)).hasDerivAt).fun_sub
      ((((hasDerivAt_id' w).sub_const 1).const_mul c₁).fun_add
        ((((hasDerivAt_id' w).sub_const 1).fun_pow 2).const_mul (c₂ / 2))) using 1
    push_cast; ring
  have hψ'_deriv : ∀ w ∈ ball (0 : ℂ) 1, HasDerivAt ψ' (deriv (deriv φ) w - c₂) w := fun w hw ↦ by
    convert (((hφ.deriv isOpen_ball).differentiableAt (isOpen_ball.mem_nhds hw)).hasDerivAt).fun_sub
      ((((hasDerivAt_id' w).sub_const 1).const_mul c₂).const_add c₁) using 1; ring
  have hψ'_lip : ∀ a ∈ S, ∀ u ∈ S, ‖ψ' u - ψ' a‖ ≤ ε * ‖u - a‖ := fun a ha u hu ↦
    hS_conv.norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℂ)
      (fun w (hw : w ∈ S) ↦ (hψ'_deriv w hw.1).hasDerivWithinAt)
      (fun w (hw : w ∈ S) ↦ (hsub ⟨hw.2, hw.1⟩).le) ha hu
  have hseg_bound : ∀ a ∈ S, ∀ b ∈ S, ‖ψ b - ψ a - ψ' a * (b - a)‖ ≤ ε * ‖b - a‖ ^ 2 := by
    intro a ha b hb
    have hseg_sub : segment ℝ a b ⊆ S := hS_conv.segment_subset ha hb
    have hseg_cl : segment ℝ a b ⊆ closedBall a ‖b - a‖ :=
      (convex_closedBall a ‖b - a‖).segment_subset (mem_closedBall_self (norm_nonneg _))
        (by simp [dist_eq_norm])
    have hmv := (convex_segment a b).norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℂ)
      (f := fun u ↦ ψ u - ψ' a * (u - a)) (f' := fun u ↦ ψ' u - ψ' a)
      (fun u hu ↦ by
        have hd_lin := ((hasDerivAt_id' u).sub_const a).const_mul (ψ' a)
        rw [mul_one] at hd_lin
        exact ((hψ_deriv u (hseg_sub hu).1).fun_sub hd_lin).hasDerivWithinAt)
      (fun u hu ↦ (hψ'_lip a ha u (hseg_sub hu)).trans
        (mul_le_mul_of_nonneg_left (by simpa [dist_eq_norm] using hseg_cl hu) hε.le))
      (left_mem_segment ℝ a b) (right_mem_segment ℝ a b)
    simpa [sub_sub, add_comm, add_left_comm, sq, mul_assoc] using hmv
  have hne : (𝓝[<] (1 : ℝ)).NeBot := nhdsLT_neBot (1 : ℝ)
  have hr_ev : ∀ᶠ r : ℝ in 𝓝[<] 1, (r : ℂ) ∈ S ∧ (r : ℂ) * z ∈ S := by
    filter_upwards [Ioo_mem_nhdsLT (max_lt one_pos (by linarith : 1 - (δ - ‖z - 1‖) < 1))]
      with r ⟨hr_lo, hr_hi⟩
    have hr_pos : 0 < r := lt_of_le_of_lt (le_max_left _ _) hr_lo
    have hr_gap : 1 - r < δ - ‖z - 1‖ := by linarith [le_max_right (0 : ℝ) (1 - (δ - ‖z - 1‖))]
    have hz_norm : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.mp hz_cl
    refine ⟨⟨by
        rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]; exact hr_hi,
      by rw [mem_ball, dist_eq_norm, show (r : ℂ) - 1 = -((1 - r : ℝ) : ℂ) by push_cast; ring,
          norm_neg, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
         linarith [norm_nonneg (z - 1)]⟩,
      ⟨by rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
          nlinarith [norm_nonneg z], ?_⟩⟩
    have htri := norm_sub_le ((r : ℂ) * (z - 1)) ((1 - r : ℝ) : ℂ)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le, Complex.norm_real,
      Real.norm_of_nonneg (by linarith)] at htri
    rw [mem_ball, dist_eq_norm,
      show (r : ℂ) * z - 1 = (r : ℂ) * (z - 1) - ((1 - r : ℝ) : ℂ) by push_cast; ring]
    nlinarith [norm_nonneg (z - 1)]
  have hr_cast : Tendsto (fun r : ℝ ↦ (r : ℂ)) (𝓝[<] 1) (𝓝 1) := by
    simpa using (Complex.continuous_ofReal.tendsto 1).mono_left nhdsWithin_le_nhds
  have hr_ball : Tendsto (fun r : ℝ ↦ (r : ℂ)) (𝓝[<] 1) (𝓝[ball 0 1] 1) :=
    tendsto_nhdsWithin_iff.mpr ⟨hr_cast, hr_ev.mono fun _ hr ↦ hr.1.1⟩
  have hψa : Tendsto (fun r : ℝ ↦ ψ (r : ℂ)) (𝓝[<] 1) (𝓝 1) := by
    simpa [ψ, hone, Function.comp_def] using (hψ_cont 1 (by simp)).tendsto.comp
      (hr_ball.mono_right (nhdsWithin_mono _ ball_subset_closedBall))
  have hψb : Tendsto (fun r : ℝ ↦ ψ ((r : ℂ) * z)) (𝓝[<] 1) (𝓝 (ψ z)) :=
    (hψ_cont z hz_cl).tendsto.comp (tendsto_nhdsWithin_iff.mpr
      ⟨by simpa using hr_cast.mul_const z, hr_ev.mono fun _ hr ↦ ball_subset_closedBall hr.2.1⟩)
  have hψ'a : Tendsto (fun r : ℝ ↦ ψ' (r : ℂ)) (𝓝[<] 1) (𝓝 0) := by
    simpa using (hc₁.comp hr_ball).sub (((hr_cast.sub_const 1).const_mul c₂).const_add c₁)
  have hba : Tendsto (fun r : ℝ ↦ (r : ℂ) * z - (r : ℂ)) (𝓝[<] 1) (𝓝 (z - 1)) := by
    simpa using (hr_cast.mul_const z).sub hr_cast
  have hineq : ‖ψ z - 1‖ ≤ ε * ‖z - 1‖ ^ 2 := le_of_tendsto_of_tendsto
    (by simpa using ((hψb.sub hψa).sub (hψ'a.mul hba)).norm) ((hba.norm.pow 2).const_mul ε)
    (hr_ev.mono fun r hr ↦ hseg_bound (r : ℂ) hr.1 ((r : ℂ) * z) hr.2)
  simpa [ψ, sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using hineq

private lemma tendsto_slope_closedBall_one {φ : ℂ → ℂ} (hφ : DifferentiableOn ℂ φ (ball 0 1))
    (hcont : ContinuousOn φ (closedBall 0 1))
    (hderiv2 : HasContinuousDerivUpTo 2 1 φ) (hone : φ 1 = 1) :
    Tendsto (fun z : ℂ ↦ (φ z - 1) / (z - 1))
      (𝓝[closedBall 0 1 \ {1}] 1) (𝓝 (boundaryIteratedDeriv 1 φ 1)) := by
  set c₁ : ℂ := boundaryIteratedDeriv 1 φ 1
  set c₂ : ℂ := boundaryIteratedDeriv 2 φ 1
  obtain ⟨δ, hδ, hquad⟩ := norm_sub_quad_le_mul_sq hφ hcont hderiv2 hone one_pos
  rw [Metric.tendsto_nhdsWithin_nhds]; intro ε hε
  refine ⟨min δ (ε / (1 + ‖c₂‖ / 2)), lt_min hδ (div_pos hε (by positivity)),
    fun z ⟨hz_cl, hz_ne⟩ hz_dist ↦ ?_⟩
  rw [dist_eq_norm] at hz_dist ⊢
  have hzne0 : z - 1 ≠ 0 := sub_ne_zero.mpr (mem_singleton_iff.mp.mt hz_ne)
  have hnorm_pos : 0 < ‖z - 1‖ := norm_pos_iff.mpr hzne0
  have hq := hquad z hz_cl (hz_dist.trans_le (min_le_left _ _))
  rw [show (φ z - 1) / (z - 1) - c₁ =
      (φ z - (1 + c₁ * (z - 1) + (c₂ / 2) * (z - 1) ^ 2)) / (z - 1) + (c₂ / 2) * (z - 1) by
    field_simp [hzne0]; ring]
  have hdiv_le : ‖(φ z - (1 + c₁ * (z - 1) + (c₂ / 2) * (z - 1) ^ 2)) / (z - 1)‖ ≤ ‖z - 1‖ := by
    rw [norm_div, div_le_iff₀ hnorm_pos, ← sq]; simpa [c₁, c₂] using hq
  have hmul_eq : ‖(c₂ / 2) * (z - 1)‖ = (‖c₂‖ / 2) * ‖z - 1‖ := by rw [norm_mul, norm_div]; norm_num
  have htri := norm_add_le ((φ z - (1 + c₁ * (z - 1) + (c₂ / 2) * (z - 1) ^ 2)) / (z - 1))
    ((c₂ / 2) * (z - 1))
  calc ‖(φ z - (1 + c₁ * (z - 1) + (c₂ / 2) * (z - 1) ^ 2)) / (z - 1) + (c₂ / 2) * (z - 1)‖
      ≤ (1 + ‖c₂‖ / 2) * ‖z - 1‖ := by linarith
    _ < (1 + ‖c₂‖ / 2) * (ε / (1 + ‖c₂‖ / 2)) :=
        mul_lt_mul_of_pos_left (hz_dist.trans_le (min_le_right _ _)) (by positivity)
    _ = ε := mul_div_cancel₀ ε (by positivity)

private lemma boundaryIteratedDeriv_one_re_pos_and_im_zero {φ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ (ball 0 1)) (hmaps : MapsTo φ (ball 0 1) (ball 0 1))
    (hcont : ContinuousOn φ (closedBall 0 1))
    (hderiv2 : HasContinuousDerivUpTo 2 1 φ) (hone : φ 1 = 1) :
    0 < (boundaryIteratedDeriv 1 φ 1).re ∧ (boundaryIteratedDeriv 1 φ 1).im = 0 := by
  have hslope := tendsto_slope_closedBall_one hφ hcont hderiv2 hone
  have hang : HasAngularDerivAt φ 1 1 (boundaryIteratedDeriv 1 φ 1) := by
    refine hasAngularDerivAt_iff.mpr
      ⟨norm_one, norm_one, hasNontangentialLimit_iff.mpr fun M _ ↦ ?_⟩
    have hsub : stolzRegion 1 M ⊆ closedBall 0 1 \ {1} := fun z hz ↦
      ⟨ball_subset_closedBall (mem_stolzRegion_iff.mp hz).1, fun h1 ↦
        (mem_ball_zero_iff.mp (mem_stolzRegion_iff.mp hz).1).ne
          (by rw [mem_singleton_iff.mp h1, norm_one])⟩
    refine (hslope.mono_left (nhdsWithin_mono _ hsub)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hz1 : 1 - z ≠ 0 := sub_ne_zero.mpr fun h ↦
      (mem_ball_zero_iff.mp (mem_stolzRegion_iff.mp hz).1).ne (by rw [← h, norm_one])
    have hz1' : z - 1 ≠ 0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp hz1))
    field_simp [hz1, hz1']; ring
  obtain ⟨hpos, heq⟩ := hang.eq_real_of_fixedPt hφ hmaps
  exact ⟨by rwa [heq, ofReal_re], by rw [heq, ofReal_im]⟩

private lemma tendsto_horodisk_quotient_sphere {φ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ (ball 0 1)) (hmaps : MapsTo φ (ball 0 1) (ball 0 1))
    (hcont : ContinuousOn φ (closedBall 0 1))
    (hderiv2 : HasContinuousDerivUpTo 2 1 φ) (hone : φ 1 = 1) :
    Tendsto (fun ζ : ℂ ↦ (1 - ‖φ ζ‖ ^ 2) / ‖1 - φ ζ‖ ^ 2) (𝓝[sphere 0 1 \ {1}] 1)
      (𝓝 ((boundaryIteratedDeriv 1 φ 1)⁻¹ - 1 +
        boundaryIteratedDeriv 2 φ 1 / (boundaryIteratedDeriv 1 φ 1) ^ 2).re) := by
  set c₁ : ℂ := boundaryIteratedDeriv 1 φ 1
  set c₂ : ℂ := boundaryIteratedDeriv 2 φ 1
  obtain ⟨hα_pos, hα_im⟩ := boundaryIteratedDeriv_one_re_pos_and_im_zero hφ hmaps hcont hderiv2 hone
  set α : ℝ := c₁.re
  have hc₁_eq : boundaryIteratedDeriv 1 φ 1 = (α : ℂ) := Complex.ext rfl hα_im
  let rem : ℂ → ℂ := fun z ↦ φ z - (1 + (α : ℂ) * (z - 1) + (c₂ / 2) * (z - 1) ^ 2)
  have hrem_tendsto : Tendsto (fun z : ℂ ↦ rem z / ‖z - 1‖ ^ 2) (𝓝[sphere 0 1 \ {1}] 1) (𝓝 0) := by
    rw [Metric.tendsto_nhdsWithin_nhds]; intro ε hε
    obtain ⟨δ, hδ, hquad⟩ := norm_sub_quad_le_mul_sq hφ hcont hderiv2 hone (half_pos hε)
    refine ⟨δ, hδ, fun z ⟨hz_sp, hz_ne⟩ hz_dist ↦ ?_⟩
    have hnorm_pos : 0 < ‖z - 1‖ ^ 2 :=
      sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (mem_singleton_iff.mp.mt hz_ne)))
    have hq := hquad z (sphere_subset_closedBall hz_sp) (by simpa [dist_eq_norm] using hz_dist)
    rw [hc₁_eq] at hq
    rw [dist_zero_right, norm_div, ← ofReal_pow, Complex.norm_real,
      Real.norm_of_nonneg hnorm_pos.le]
    exact ((div_le_iff₀ hnorm_pos).mpr hq).trans_lt (half_lt_self hε)
  have hslope_sp : Tendsto (fun z : ℂ ↦ ‖1 - φ z‖ ^ 2 / ‖z - 1‖ ^ 2)
      (𝓝[sphere 0 1 \ {1}] 1) (𝓝 (α ^ 2)) := by
    have hnorm_sq := ((tendsto_slope_closedBall_one hφ hcont hderiv2 hone).mono_left
      (nhdsWithin_mono _ (sdiff_subset_sdiff_left sphere_subset_closedBall))).norm.pow 2
    rw [hc₁_eq, Complex.norm_real, Real.norm_of_nonneg hα_pos.le] at hnorm_sq
    exact hnorm_sq.congr' (Eventually.of_forall fun z ↦ by rw [norm_div, div_pow, norm_sub_rev])
  have hnum_sp : Tendsto (fun z : ℂ ↦ (1 - ‖φ z‖ ^ 2) / ‖z - 1‖ ^ 2)
      (𝓝[sphere 0 1 \ {1}] 1) (𝓝 (α + c₂.re - α ^ 2)) := by
    have hpoly_lim : Tendsto (fun z : ℂ ↦ α + c₂.re * z.re - c₂.im * z.im)
        (𝓝[sphere 0 1 \ {1}] 1) (𝓝 (α + c₂.re)) := by
      have hc : Continuous (fun z : ℂ ↦ α + c₂.re * z.re - c₂.im * z.im) := by fun_prop
      simpa using (hc.tendsto 1).mono_left nhdsWithin_le_nhds
    have ht3 : Tendsto (fun z : ℂ ↦ 2 * (rem z / (‖z - 1‖ ^ 2 : ℂ)).re)
        (𝓝[sphere 0 1 \ {1}] 1) (𝓝 0) := by
      simpa using ((Complex.continuous_re.tendsto 0).comp hrem_tendsto).const_mul 2
    have hmain : Tendsto (fun z : ℂ ↦ α + c₂.re * z.re - c₂.im * z.im -
        2 * (rem z / (‖z - 1‖ ^ 2 : ℂ)).re - ‖1 - φ z‖ ^ 2 / ‖z - 1‖ ^ 2)
        (𝓝[sphere 0 1 \ {1}] 1) (𝓝 (α + c₂.re - α ^ 2)) := by
      convert (hpoly_lim.sub ht3).sub hslope_sp using 2; ring
    refine hmain.congr' (eventually_nhdsWithin_of_forall fun z ⟨hz_sp, hz_ne⟩ ↦ ?_)
    have hu0 : ‖z - 1‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr (mem_singleton_iff.mp.mt hz_ne))
    have hz_sq : z.re ^ 2 + z.im ^ 2 = 1 := by
      have h := congrArg (· ^ 2) (mem_sphere_zero_iff_norm.mp hz_sp)
      rw [Complex.sq_norm, Complex.normSq_apply] at h; nlinarith
    have hu_sq : ‖z - 1‖ ^ 2 = 2 * (1 - z.re) := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp only [sub_re, sub_im, one_re, one_im]
      nlinarith
    have h1_sub_norm : 1 - ‖φ z‖ ^ 2 = 2 * (1 - (φ z).re) - ‖1 - φ z‖ ^ 2 := by
      simp only [Complex.sq_norm, Complex.normSq_apply, sub_re, sub_im, one_re, one_im]; ring
    have hφ_re : (φ z).re = 1 + α * (z.re - 1) +
        (1 / 2 : ℝ) * (c₂.re * ((z.re - 1) ^ 2 - z.im ^ 2) - c₂.im * (2 * (z.re - 1) * z.im)) +
        (rem z).re := by
      rw [show φ z = 1 + (α : ℂ) * (z - 1) + (c₂ / 2) * (z - 1) ^ 2 + rem z by simp [rem], sq]
      simp only [add_re, one_re, mul_re, mul_im, sub_re, sub_im, one_im, ofReal_re, ofReal_im,
        zero_mul, sub_zero, div_ofNat_re, div_ofNat_im]; ring
    change α + c₂.re * z.re - c₂.im * z.im - 2 * (rem z / (‖z - 1‖ ^ 2 : ℂ)).re -
        ‖1 - φ z‖ ^ 2 / ‖z - 1‖ ^ 2 = (1 - ‖φ z‖ ^ 2) / ‖z - 1‖ ^ 2
    rw [← ofReal_pow, div_ofReal_re, h1_sub_norm, hφ_re]
    field_simp [hu0]; rw [hu_sq]; linear_combination -c₂.re * hz_sq
  have htarget_eq : (α + c₂.re - α ^ 2) / α ^ 2 = (c₁⁻¹ - 1 + c₂ / c₁ ^ 2).re := by
    have hc₁_val : c₁ = (α : ℂ) := hc₁_eq
    rw [hc₁_val, ← ofReal_inv, ← ofReal_pow]
    simp only [add_re, sub_re, one_re, ofReal_re, div_ofReal_re]; field_simp [hα_pos.ne']; ring
  rw [← htarget_eq]
  refine (hnum_sp.div hslope_sp (pow_ne_zero 2 hα_pos.ne')).congr'
    (eventually_nhdsWithin_of_forall fun z ⟨_, hz_ne⟩ ↦ div_div_div_cancel_right₀
      (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (mem_singleton_iff.mp.mt hz_ne)))).ne' _ _)

/-- **Bourdon's subdisk containment criterion**: let `φ` be a holomorphic self-map of
`ball (0 : ℂ) 1` extending continuously to `closedBall (0 : ℂ) 1`, with continuous iterated
derivatives up to order `2` at `1`, `φ 1 = 1`, and `‖φ ζ‖ < 1` on `sphere (0 : ℂ) 1 \ {1}`. If
`((boundaryIteratedDeriv 1 φ 1)⁻¹ - 1 +
boundaryIteratedDeriv 2 φ 1 / (boundaryIteratedDeriv 1 φ 1) ^ 2).re` is strictly positive, then `φ`
maps `ball (0 : ℂ) 1` into a proper subdisk internally tangent at `1`. -/
theorem exists_isInternallyTangentSubdisk_of_re_pos {φ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ (ball 0 1)) (hmaps : MapsTo φ (ball 0 1) (ball 0 1))
    (hcont : ContinuousOn φ (closedBall 0 1))
    (hderiv2 : HasContinuousDerivUpTo 2 1 φ) (hone : φ 1 = 1)
    (hbdry : ∀ ζ ∈ sphere 0 1 \ {1}, ‖φ ζ‖ < 1)
    (hre : 0 < ((boundaryIteratedDeriv 1 φ 1)⁻¹ - 1 +
      boundaryIteratedDeriv 2 φ 1 / (boundaryIteratedDeriv 1 φ 1) ^ 2).re) :
    ∃ U : Set ℂ, IsInternallyTangentSubdisk U 1 ∧ MapsTo φ (ball 0 1) U := by
  set L : ℝ := ((boundaryIteratedDeriv 1 φ 1)⁻¹ - 1 +
    boundaryIteratedDeriv 2 φ 1 / (boundaryIteratedDeriv 1 φ 1) ^ 2).re
  let q : ℂ → ℝ := fun ζ ↦ (1 - ‖φ ζ‖ ^ 2) / ‖1 - φ ζ‖ ^ 2
  obtain ⟨δ₀, hδ₀, hδ_sub⟩ := Metric.mem_nhdsWithin_iff.mp
    (tendsto_horodisk_quotient_sphere hφ hmaps hcont hderiv2 hone
      (isOpen_lt continuous_const continuous_id |>.mem_nhds (half_lt_self hre)))
  set δ : ℝ := min δ₀ 1
  set K : Set ℂ := {ζ ∈ sphere 0 1 | δ ≤ ‖ζ - 1‖}
  have hK_diff : K ⊆ sphere 0 1 \ {1} := fun ζ ⟨hζ_sp, hζ_δ⟩ ↦ ⟨hζ_sp, fun hζ1 ↦ by
    have : 0 < δ := lt_min hδ₀ one_pos
    rw [mem_singleton_iff.mp hζ1, sub_self, norm_zero] at hζ_δ; linarith⟩
  have hφK : ContinuousOn φ K := hcont.mono fun ζ hζ ↦ sphere_subset_closedBall hζ.1
  obtain ⟨ζ₀, hζ₀K, hζ₀_min⟩ := ((isCompact_sphere (0 : ℂ) 1).inter_right
    (isClosed_le continuous_const (continuous_id.sub continuous_const).norm)).exists_isMinOn
    ⟨-1, by simp, (min_le_right δ₀ 1).trans (by norm_num)⟩
    ((continuousOn_const.sub (hφK.norm.pow 2)).div ((continuousOn_const.sub hφK).norm.pow 2)
      fun ζ hζ ↦ (sq_pos_of_pos (norm_pos_iff.mpr fun h0 ↦
        (hbdry ζ (hK_diff hζ)).ne (by rw [← sub_eq_zero.mp h0, norm_one]))).ne')
  have hlt0 := hbdry ζ₀ (hK_diff hζ₀K)
  set ε₀ : ℝ := min (L / 2) (q ζ₀)
  have hε₀ : 0 < ε₀ := lt_min (half_pos hre) (div_pos (by nlinarith [norm_nonneg (φ ζ₀)])
    (sq_pos_of_pos (norm_pos_iff.mpr fun h0 ↦ hlt0.ne (by rw [← sub_eq_zero.mp h0, norm_one]))))
  have hq_ge : ∀ ζ ∈ sphere 0 1 \ {1}, ε₀ ≤ q ζ := fun ζ hζ ↦ by
    by_cases hlt_δ : ‖ζ - 1‖ < δ
    · refine (min_le_left _ _).trans (hδ_sub ⟨?_, hζ⟩).le
      rw [mem_ball, dist_eq_norm]; exact hlt_δ.trans_le (min_le_left _ _)
    · exact (min_le_right _ _).trans (hζ₀_min ⟨hζ.1, not_lt.mp hlt_δ⟩)
  set ρ : ℝ := 1 / (1 + ε₀)
  have hρ0 : 0 < ρ := div_pos one_pos (by linarith)
  have hρ1 : ρ < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hρ_rel : 1 - ρ = ρ * ε₀ := by simp [ρ]; field_simp; ring
  let g : ℂ → ℂ := fun z ↦ φ z - ((1 - ρ : ℝ) : ℂ)
  have hg_dc : DiffContOnCl ℂ g (ball 0 1) :=
    ⟨hφ.sub (differentiableOn_const _),
      (closure_ball (0 : ℂ) one_ne_zero).symm ▸ hcont.sub continuousOn_const⟩
  have hg_cl : ∀ z ∈ closure (ball 0 1), ‖g z‖ ≤ ρ := fun z hz ↦
    Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hg_dc (by
      rw [frontier_ball (0 : ℂ) one_ne_zero]; intro ζ hζ
      suffices φ ζ ∈ closedBall ((1 - ρ : ℝ) : ℂ) ρ by simpa [g, mem_closedBall, dist_eq_norm]
      rw [mem_closedBall_one_sub_iff hρ0.le]
      rcases eq_or_ne ζ 1 with rfl | hne
      · simp [hone]
      · have h1_ne : 1 - φ ζ ≠ 0 :=
          fun h0 ↦ (hbdry ζ ⟨hζ, hne⟩).ne (by rw [← sub_eq_zero.mp h0, norm_one])
        rw [hρ_rel, mul_assoc]
        exact mul_le_mul_of_nonneg_left
          ((le_div_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr h1_ne))).mp (hq_ge ζ ⟨hζ, hne⟩)) hρ0.le) hz
  refine ⟨ball ((1 - ρ : ℝ) • (1 : ℂ)) ρ, ⟨by simp, ρ, ⟨hρ0, hρ1⟩, rfl⟩, fun z hz ↦ ?_⟩
  rw [Complex.real_smul, mul_one, mem_ball, dist_eq_norm]
  refine (hg_cl z (subset_closure hz)).lt_of_ne fun heq ↦ ?_
  have hconst := Complex.eqOn_closure_of_isPreconnected_of_isMaxOn_norm
    (convex_ball (0 : ℂ) 1).isPreconnected isOpen_ball hg_dc hz fun w hw ↦ by
      simpa [heq] using hg_cl w (subset_closure hw)
  have hg0 : g 0 = g 1 :=
    (hconst (subset_closure (mem_ball_self one_pos))).trans (hconst one_mem_closure_ball).symm
  have hφ0 : φ 0 = 1 := by dsimp [g] at hg0; rw [hone] at hg0; linear_combination hg0
  exact (mem_ball_zero_iff.mp (hmaps (mem_ball_self one_pos))).ne (by rw [hφ0, norm_one])

/-- Smooth specialization of `exists_isInternallyTangentSubdisk_of_re_pos` yielding
`IsEssentiallyLinearFractional φ` when `φ` is `C^3` at `1`. -/
theorem isEssentiallyLinearFractional_of_contDiffAt_re_pos {φ : ℂ → ℂ} (hc : ContDiffAt ℂ 3 φ 1)
    (hφ : DifferentiableOn ℂ φ (ball 0 1)) (hcont : ContinuousOn φ (closedBall 0 1))
    (hmaps : MapsTo φ (ball 0 1) (ball 0 1)) (hone : φ 1 = 1)
    (hbdry : ∀ ζ ∈ sphere 0 1 \ {1}, ‖φ ζ‖ < 1)
    (hre : 0 < ((deriv φ 1)⁻¹ - 1 + iteratedDeriv 2 φ 1 / (deriv φ 1) ^ 2).re) :
    IsEssentiallyLinearFractional φ := by
  have hc3 : ContDiffAt ℂ (3 : ℕ) φ 1 := hc
  have hup3 : HasContinuousDerivUpTo 3 1 φ := HasContinuousDerivUpTo.of_contDiffAt hφ hc3
  have hb1 := boundaryIteratedDeriv_one_of_contDiffAt hc3 one_mem_closure_ball (by omega)
  have hb2 := boundaryIteratedDeriv_two_of_contDiffAt hc3 one_mem_closure_ball (by omega)
  obtain ⟨U, hU, hU_maps⟩ := exists_isInternallyTangentSubdisk_of_re_pos
    hφ hmaps hcont (hup3.mono (by omega)) hone hbdry (by rwa [hb1, hb2])
  have hpre : boundaryClusterPreimage φ 1 = {1} := by
    rw [boundaryClusterPreimage_eq_of_continuousOn hcont]
    ext γ; simp only [Set.mem_ofPred_eq, mem_singleton_iff]
    exact ⟨fun ⟨hγ_sp, hφγ⟩ ↦ by_contra fun hne ↦
      lt_irrefl (1 : ℝ) (by simpa [hφγ] using hbdry γ ⟨hγ_sp, hne⟩),
      by rintro rfl; exact ⟨by simp, hone⟩⟩
  exact ⟨hφ, hmaps, 1, by simp, ⟨U, hU, hU_maps⟩, 1, by simp, hpre, hup3 3 le_rfl⟩

end BourdonSubdiskCriterion

/-! ### Section 5: Canonical Benchmark Witnesses and Open Conjecture -/

section WitnessesAndConjecture

private lemma hasDerivAt_linFrac (a b c d : ℂ) {z : ℂ} (hden : c - d * z ≠ 0) :
    HasDerivAt (fun w : ℂ ↦ (a + b * w) / (c - d * w)) ((a * d + b * c) / (c - d * z) ^ 2) z := by
  convert ((hasDerivAt_const z a).fun_add ((hasDerivAt_id' z).const_mul b)).fun_div
    ((hasDerivAt_const z c).fun_sub ((hasDerivAt_id' z).const_mul d)) hden using 1
  field_simp [hden]; ring

private lemma iteratedDeriv_two_linFrac (a b c d : ℂ) {z : ℂ} (hden : c - d * z ≠ 0) :
    iteratedDeriv 2 (fun w : ℂ ↦ (a + b * w) / (c - d * w)) z =
      2 * d * (a * d + b * c) / (c - d * z) ^ 3 := by
  rw [show iteratedDeriv 2 (fun w : ℂ ↦ (a + b * w) / (c - d * w)) =
    iteratedDeriv (1 + 1) (fun w : ℂ ↦ (a + b * w) / (c - d * w)) from rfl,
    iteratedDeriv_succ, iteratedDeriv_one]
  have hopen : IsOpen {w : ℂ | c - d * w ≠ 0} :=
    isOpen_ne_fun (continuous_const.sub (continuous_const.mul continuous_id)) continuous_const
  have heq : deriv (fun w : ℂ ↦ (a + b * w) / (c - d * w)) =ᶠ[𝓝 z]
      fun w ↦ (a * d + b * c) * ((c - d * w) ^ 2)⁻¹ := by
    filter_upwards [hopen.mem_nhds hden] with w hw
    rw [(hasDerivAt_linFrac a b c d hw).deriv, div_eq_mul_inv]
  rw [heq.deriv_eq, ((((hasDerivAt_const z c).fun_sub ((hasDerivAt_id' z).const_mul d)).fun_pow 2
    ).fun_inv (pow_ne_zero 2 hden) |>.const_mul (a * d + b * c)).deriv]
  field_simp [hden]; push_cast; ring

/-- Canonical **parabolic linear-fractional map** with step parameter `s : ℂ`. -/
noncomputable def parabolicLinFrac (s z : ℂ) : ℂ := (s + (2 - s) * z) / ((s + 2) - s * z)

theorem parabolicLinFrac_def (s z : ℂ) :
    parabolicLinFrac s z = (s + (2 - s) * z) / ((s + 2) - s * z) := by rfl

@[simp, grind =]
theorem parabolicLinFrac_one (s : ℂ) : parabolicLinFrac s 1 = 1 := by
  rw [parabolicLinFrac_def, show (s + 2) - s * 1 = (2 : ℂ) by ring,
    show s + (2 - s) * 1 = (2 : ℂ) by ring]; norm_num

@[simp, grind =]
theorem parabolicLinFrac_zero_left (z : ℂ) : parabolicLinFrac 0 z = z := by
  rw [parabolicLinFrac_def]; ring_nf

private lemma parabolicLinFrac_denom_ne_zero {s z : ℂ} (hs : 0 < s.re) (hz : z ∈ closedBall 0 1) :
    (s + 2) - s * z ≠ 0 := by
  have hz_norm : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.mp hz
  have hlt : ‖s‖ < ‖s + 2‖ := lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) (by
    simp only [Complex.sq_norm, Complex.normSq_apply, add_re, add_im]; norm_num; linarith)
  intro h0
  have hsz : ‖s * z‖ < ‖s + 2‖ := by rw [norm_mul]; nlinarith [norm_nonneg s, norm_nonneg z]
  rw [sub_eq_zero.mp h0] at hsz; exact lt_irrefl _ hsz

private lemma cayley_re_eq_div {u : ℂ} (hu : u ≠ 1) :
    ((1 + u) / (1 - u)).re = (1 - ‖u‖ ^ 2) / ‖1 - u‖ ^ 2 := by
  have h1u : 1 - u ≠ 0 := sub_ne_zero.mpr hu.symm
  rw [Complex.div_re, Complex.normSq_eq_norm_sq]
  simp only [add_re, one_re, sub_re, add_im, one_im, zero_add, sub_im, zero_sub,
    Complex.sq_norm, Complex.normSq_apply]
  field_simp [(sq_pos_of_pos (norm_pos_iff.mpr h1u)).ne']; ring

private lemma cayley_parabolicLinFrac_of_mem_closedBall {s z : ℂ} (hs : 0 < s.re)
    (hz : z ∈ closedBall 0 1) (hz1 : z ≠ 1) : parabolicLinFrac s z ≠ 1 ∧
      (1 + parabolicLinFrac s z) / (1 - parabolicLinFrac s z) = (1 + z) / (1 - z) + s := by
  have hden : (s + 2) - s * z ≠ 0 := parabolicLinFrac_denom_ne_zero hs hz
  have h1z : 1 - z ≠ 0 := sub_ne_zero.mpr hz1.symm
  have h1_sub : 1 - parabolicLinFrac s z = 2 * (1 - z) / ((s + 2) - s * z) := by
    rw [parabolicLinFrac_def]; field_simp [hden]; ring
  have h1_add : 1 + parabolicLinFrac s z = 2 * (1 + s + (1 - s) * z) / ((s + 2) - s * z) := by
    rw [parabolicLinFrac_def]; field_simp [hden]; ring
  refine ⟨fun hw1 ↦ mul_ne_zero two_ne_zero h1z
    ((div_eq_zero_iff.mp ((sub_self (1 : ℂ)) ▸ hw1 ▸ h1_sub).symm).resolve_right hden), ?_⟩
  rw [h1_add, h1_sub, div_div_div_cancel_right₀ hden]; field_simp [h1z]; ring

/-- **Cayley conjugation** for `PaperLib.Complex.parabolicLinFrac` on `ball (0 : ℂ) 1`
(`0 < s.re`). -/
theorem cayley_parabolicLinFrac {s z : ℂ} (hs : 0 < s.re) (hz : z ∈ ball 0 1) :
    (1 + parabolicLinFrac s z) / (1 - parabolicLinFrac s z) = (1 + z) / (1 - z) + s :=
  (cayley_parabolicLinFrac_of_mem_closedBall hs (ball_subset_closedBall hz)
    (fun h1 ↦ (mem_ball_zero_iff.mp hz).ne (by rw [h1, norm_one]))).2

private lemma norm_parabolicLinFrac_lt_one_of_mem_closedBall {s z : ℂ} (hs : 0 < s.re)
    (hz : z ∈ closedBall 0 1) (hz1 : z ≠ 1) : ‖parabolicLinFrac s z‖ < 1 := by
  obtain ⟨hw_ne1, hcay⟩ := cayley_parabolicLinFrac_of_mem_closedBall hs hz hz1
  have hz_re : 0 ≤ ((1 + z) / (1 - z)).re := by
    rw [cayley_re_eq_div hz1]
    exact div_nonneg (by nlinarith [mem_closedBall_zero_iff.mp hz, norm_nonneg z]) (sq_nonneg _)
  have hw_re : 0 < ((1 + parabolicLinFrac s z) / (1 - parabolicLinFrac s z)).re := by
    rw [hcay, add_re]; linarith
  rw [cayley_re_eq_div hw_ne1] at hw_re
  have hpos := (div_pos_iff_of_pos_right
    (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hw_ne1.symm)))).mp hw_re
  nlinarith [norm_nonneg (parabolicLinFrac s z)]

/-- For `0 < s.re`, `parabolicLinFrac s` maps `ball (0 : ℂ) 1` into `ball (0 : ℂ) 1`. -/
theorem mapsTo_parabolicLinFrac {s : ℂ} (hs : 0 < s.re) :
    MapsTo (parabolicLinFrac s) (ball 0 1) (ball 0 1) := fun z hz ↦
  mem_ball_zero_iff.mpr (norm_parabolicLinFrac_lt_one_of_mem_closedBall hs
    (ball_subset_closedBall hz) fun h1 ↦ (mem_ball_zero_iff.mp hz).ne (by rw [h1, norm_one]))

/-- The first derivative of `parabolicLinFrac s` at `1` equals `1`. -/
@[simp]
theorem deriv_parabolicLinFrac_one (s : ℂ) : deriv (parabolicLinFrac s) 1 = 1 := by
  have hden : (s + 2) - s * (1 : ℂ) ≠ 0 := by
    rw [show (s + 2) - s * (1 : ℂ) = 2 by ring]; exact two_ne_zero
  change deriv (fun z : ℂ ↦ (s + (2 - s) * z) / ((s + 2) - s * z)) 1 = 1
  rw [(hasDerivAt_linFrac s (2 - s) (s + 2) s hden).deriv,
    show (s + 2) - s * (1 : ℂ) = 2 by ring]; ring

/-- The second derivative of `parabolicLinFrac s` at `1` equals `s`. -/
@[simp]
theorem iteratedDeriv_two_parabolicLinFrac_one (s : ℂ) :
    iteratedDeriv 2 (parabolicLinFrac s) 1 = s := by
  have hden : (s + 2) - s * (1 : ℂ) ≠ 0 := by
    rw [show (s + 2) - s * (1 : ℂ) = 2 by ring]; exact two_ne_zero
  change iteratedDeriv 2 (fun z : ℂ ↦ (s + (2 - s) * z) / ((s + 2) - s * z)) 1 = s
  rw [iteratedDeriv_two_linFrac s (2 - s) (s + 2) s hden,
    show (s + 2) - s * (1 : ℂ) = 2 by ring]; ring

/-- For `0 < s.re`, `parabolicLinFrac s` is essentially linear fractional. -/
theorem isEssentiallyLinearFractional_parabolicLinFrac {s : ℂ} (hs : 0 < s.re) :
    IsEssentiallyLinearFractional (parabolicLinFrac s) := by
  have hc : ContDiffAt ℂ 3 (parabolicLinFrac s) 1 :=
    (contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id)).div
      (contDiffAt_const.sub (contDiffAt_const.mul contDiffAt_id))
      (by rw [show (s + 2) - s * (1 : ℂ) = 2 by ring]; exact two_ne_zero)
  have hdiff_cl : DifferentiableOn ℂ (parabolicLinFrac s) (closedBall 0 1) :=
    ((differentiableOn_const s).add ((differentiableOn_const (2 - s)).mul differentiableOn_id)).div
      ((differentiableOn_const (s + 2)).sub ((differentiableOn_const s).mul differentiableOn_id))
      fun _ hz ↦ parabolicLinFrac_denom_ne_zero hs hz
  refine isEssentiallyLinearFractional_of_contDiffAt_re_pos hc
    (hdiff_cl.mono ball_subset_closedBall) hdiff_cl.continuousOn (mapsTo_parabolicLinFrac hs)
    (parabolicLinFrac_one s) (fun ζ ⟨hζ_sp, hζ_ne⟩ ↦
      norm_parabolicLinFrac_lt_one_of_mem_closedBall hs (sphere_subset_closedBall hζ_sp) hζ_ne) ?_
  rw [deriv_parabolicLinFrac_one, iteratedDeriv_two_parabolicLinFrac_one]; simpa using hs

/-- The first derivative of `z ↦ 2 / (3 - z)` at `1` equals `1 / 2`. -/
theorem deriv_two_div_three_sub_one : deriv (fun z : ℂ ↦ (2 : ℂ) / (3 - z)) 1 = 1 / 2 := by
  rw [show (fun z : ℂ ↦ (2 : ℂ) / (3 - z)) = fun z : ℂ ↦ (2 + 0 * z) / (3 - 1 * z) by ext z; ring,
    (hasDerivAt_linFrac 2 0 3 1 (by norm_num)).deriv]; norm_num

/-- The second derivative of `z ↦ 2 / (3 - z)` at `1` equals `1 / 2`. -/
theorem iteratedDeriv_two_two_div_three_sub_one :
    iteratedDeriv 2 (fun z : ℂ ↦ (2 : ℂ) / (3 - z)) 1 = 1 / 2 := by
  rw [show (fun z : ℂ ↦ (2 : ℂ) / (3 - z)) = fun z : ℂ ↦ (2 + 0 * z) / (3 - 1 * z) by ext z; ring,
    iteratedDeriv_two_linFrac 2 0 3 1 (by norm_num)]; norm_num

/-- Hyperbolic linear-fractional witness: `z ↦ 2 / (3 - z)` is essentially linear fractional. -/
theorem isEssentiallyLinearFractional_two_div_three_sub :
    IsEssentiallyLinearFractional (fun z : ℂ ↦ (2 : ℂ) / (3 - z)) := by
  have hnorm_lt : ∀ z ∈ closedBall (0 : ℂ) 1, z ≠ 1 → ‖(2 : ℂ) / (3 - z)‖ < 1 := fun z hz hz1 ↦ by
    have hz_re : z.re ≤ 1 := (Complex.re_le_norm z).trans (mem_closedBall_zero_iff.mp hz)
    have h1z : 0 < ‖1 - z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hz1.symm))
    have hid : ‖(3 : ℂ) - z‖ ^ 2 - 4 = ‖1 - z‖ ^ 2 + 4 * (1 - z.re) := by
      simp only [Complex.sq_norm, Complex.normSq_apply, sub_re, sub_im, one_re, one_im]; norm_num
      ring
    have hgt : (2 : ℝ) < ‖(3 : ℂ) - z‖ := by nlinarith [norm_nonneg ((3 : ℂ) - z)]
    rwa [norm_div, Complex.norm_ofNat, div_lt_one (by linarith)]
  have hdiff_cl : DifferentiableOn ℂ (fun z : ℂ ↦ (2 : ℂ) / (3 - z)) (closedBall 0 1) :=
    (differentiableOn_const 2).div (differentiableOn_const 3 |>.sub differentiableOn_id)
      fun z hz h0 ↦ by
        have hz_le := mem_closedBall_zero_iff.mp hz
        rw [(sub_eq_zero.mp h0).symm] at hz_le; norm_num at hz_le
  refine isEssentiallyLinearFractional_of_contDiffAt_re_pos
    (contDiffAt_const.div (contDiffAt_const.sub contDiffAt_id) (by norm_num))
    (hdiff_cl.mono ball_subset_closedBall) hdiff_cl.continuousOn
    (fun z hz ↦ mem_ball_zero_iff.mpr (hnorm_lt z (ball_subset_closedBall hz) fun h1 ↦
      (mem_ball_zero_iff.mp hz).ne (by rw [h1, norm_one])))
    (by norm_num) (fun ζ ⟨hζ_sp, hζ_ne⟩ ↦ hnorm_lt ζ (sphere_subset_closedBall hζ_sp) hζ_ne) ?_
  rw [deriv_two_div_three_sub_one, iteratedDeriv_two_two_div_three_sub_one]; norm_num

/-- Negative witness: `id` is not essentially linear fractional. -/
theorem not_isEssentiallyLinearFractional_id : ¬ IsEssentiallyLinearFractional (id : ℂ → ℂ) := by
  rintro ⟨_, _, _, _, ⟨U, hU, hU_maps⟩, _⟩
  exact hU.ssubset_ball.not_subset fun _ hz ↦ hU_maps hz

/-- Negative witness: `z ↦ (1 / 2) * z ^ 2 + 1 / 2` is not essentially linear fractional. -/
theorem not_isEssentiallyLinearFractional_half_sq_add_half :
    ¬ IsEssentiallyLinearFractional (fun z : ℂ ↦ (1 / 2 : ℂ) * z ^ 2 + 1 / 2) := by
  set φ : ℂ → ℂ := fun z ↦ (1 / 2 : ℂ) * z ^ 2 + 1 / 2
  intro hφ
  have hcont : Continuous φ := by fun_prop
  have hlim : Tendsto φ (𝓝[ball 0 1] 1) (𝓝 1) := by
    have ht := (hcont.tendsto (1 : ℂ)).mono_left (nhdsWithin_le_nhds (s := ball 0 1))
    rwa [show φ 1 = 1 by simp [φ]; norm_num] at ht
  have hpre1 : boundaryClusterPreimage φ 1 = {1} := hφ.boundaryClusterPreimage_one_eq hlim
  have hm1 : (-1 : ℂ) ∈ boundaryClusterPreimage φ 1 := by
    rw [boundaryClusterPreimage_eq_of_continuousOn hcont.continuousOn]
    exact ⟨by simp, by simp [φ]; norm_num⟩
  rw [hpre1, mem_singleton_iff] at hm1; norm_num at hm1

/-- **Uniformly convergent iteration conjecture for essentially linear fractional maps**
(Doctor, Hodges, Kaschner, McFarland, and Thompson, *Spectra of Weighted Composition Operators
with Quadratic Symbols*, `arXiv:2111.07853v1`, 2021): every essentially linear fractional self-map
`φ` of `ball (0 : ℂ) 1` having a single interior or boundary cluster fixed point `w` in
`closedBall (0 : ℂ) 1` has iterates `φ^[n]` converging to `w` uniformly on `ball (0 : ℂ) 1`. -/
def EssentiallyLinearFractionalUCIConjecture : Prop :=
  ∀ (φ : ℂ → ℂ) (w : ℂ), IsEssentiallyLinearFractional φ → w ∈ closedBall 0 1 →
    ({z ∈ ball 0 1 | φ z = z} ∪
      {γ ∈ sphere 0 1 | MapClusterPt γ (𝓝[ball 0 1] γ) φ}) = {w} →
    TendstoUniformlyOn (fun n z ↦ φ^[n] z) (fun _ ↦ w) atTop (ball 0 1)

theorem essentiallyLinearFractionalUCIConjecture_def :
    EssentiallyLinearFractionalUCIConjecture ↔
      ∀ (φ : ℂ → ℂ) (w : ℂ), IsEssentiallyLinearFractional φ → w ∈ closedBall 0 1 →
        ({z ∈ ball 0 1 | φ z = z} ∪
          {γ ∈ sphere 0 1 | MapClusterPt γ (𝓝[ball 0 1] γ) φ}) = {w} →
        TendstoUniformlyOn (fun n z ↦ φ^[n] z) (fun _ ↦ w) atTop (ball 0 1) := by rfl

@[grind =]
theorem essentiallyLinearFractionalUCIConjecture_iff :
    EssentiallyLinearFractionalUCIConjecture ↔
      ∀ (φ : ℂ → ℂ) (w : ℂ), IsEssentiallyLinearFractional φ → w ∈ closedBall 0 1 →
        ({z ∈ ball 0 1 | φ z = z} ∪
          {γ ∈ sphere 0 1 | MapClusterPt γ (𝓝[ball 0 1] γ) φ}) = {w} →
        TendstoUniformlyOn (fun n z ↦ φ^[n] z) (fun _ ↦ w) atTop (ball 0 1) := by rfl

end WitnessesAndConjecture

end PaperLib.Complex
