/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat.SecD_3_3P3.RapidDecaySeq
public import PaperLib.Analysis.LocallyConvex.ProjectiveTensor

import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Group
import TauCeti.Analysis.LocallyConvex.Multilinear

/-!
# Projective Tensor Products, Grothendieck Series, and Coordinate Expansions

Universal bilinear lifts on `LocallyConvex.CompletedProjectiveTensor`, separate-to-joint
continuity on Fréchet spaces, Grothendieck's infinite series representation
(`exists_grothendieck_series`), and the canonical coordinate map
$\theta : \mathcal{S}(\Gamma) \widehat{\otimes}_\pi V \to V^\Gamma$ with unconditional Schauder
expansion, injectivity, and functorial naturality.

## Main declarations

* `HarmonicAnalysis.SchwartzBruhat.completedProjectiveTensorCongr`,
  `liftCompletedProjectiveTensor`, `seminorm_liftCompletedProjectiveTensor_le`.
* `HarmonicAnalysis.SchwartzBruhat.continuous_bilinear_of_separately_continuous`,
  `liftSeparatelyContinuousBilinear`.
* `HarmonicAnalysis.SchwartzBruhat.summable_of_summable_seminorm`,
  `summable_grothendieck_series`, `exists_grothendieck_series`, `hasSum_map_grothendieck_series`.
* `HarmonicAnalysis.SchwartzBruhat.rapidDecayTensorCoord`,
  `weight_mul_seminorm_rapidDecayTensorCoord_le`, `rapidDecayTensorTheta`,
  `hasSum_tmul_single_rapidDecayTensorCoord`, `injective_rapidDecayTensorTheta`,
  `hasSum_rapidDecayTensorTheta_of_grothendieck_series`, `rapidDecayTensorCoord_map_id_left`,
  `rapidDecayTensorCoord_map_extendByZero_mem`, `rapidDecayTensorCoord_map_extendByZero_notMem`,
  `rapidDecayTensorCoord_map_congrMulEquiv`.

## Source correspondence

Self-contained projective tensor-product series and coordinate-expansion infrastructure for
Schwartz–Bruhat spaces on locally compact abelian groups, following Schaefer, *Topological Vector
Spaces*, Ch. III, §§5–6.
-/

@[expose] public section

noncomputable section

open Complex Filter LocallyConvex Set Topology
open scoped BigOperators ComplexOrder NNReal Real TensorProduct Uniformity

namespace HarmonicAnalysis.SchwartzBruhat

/-! ### Functorial equivalences on `CompletedProjectiveTensor` -/

section TensorCongr

variable {E₁ E₂ F₁ F₂ : Type*}
  [AddCommGroup E₁] [Module ℂ E₁] [TopologicalSpace E₁]
  [AddCommGroup E₂] [Module ℂ E₂] [TopologicalSpace E₂]
  [AddCommGroup F₁] [Module ℂ F₁] [TopologicalSpace F₁]
  [AddCommGroup F₂] [Module ℂ F₂] [TopologicalSpace F₂]

/-- Functorial continuous linear equivalence `e₁ ⊗̂ e₂` between completed projective tensor
products induced by continuous linear equivalences `e₁ : E₁ ≃L[ℂ] E₂` and `e₂ : F₁ ≃L[ℂ] F₂`. -/
def completedProjectiveTensorCongr (e₁ : E₁ ≃L[ℂ] E₂) (e₂ : F₁ ≃L[ℂ] F₂) :
    CompletedProjectiveTensor ℂ E₁ F₁ ≃L[ℂ] CompletedProjectiveTensor ℂ E₂ F₂ :=
  ContinuousLinearEquiv.equivOfInverse
    (CompletedProjectiveTensor.map e₁.toContinuousLinearMap e₂.toContinuousLinearMap)
    (CompletedProjectiveTensor.map e₁.symm.toContinuousLinearMap e₂.symm.toContinuousLinearMap)
    (fun u ↦ by
      have hc := CompletedProjectiveTensor.map_comp e₁.symm.toContinuousLinearMap
        e₁.toContinuousLinearMap e₂.symm.toContinuousLinearMap e₂.toContinuousLinearMap
      rw [show e₁.symm.toContinuousLinearMap.comp e₁.toContinuousLinearMap =
          ContinuousLinearMap.id ℂ E₁ by ext x; simp,
        show e₂.symm.toContinuousLinearMap.comp e₂.toContinuousLinearMap =
          ContinuousLinearMap.id ℂ F₁ by ext y; simp, CompletedProjectiveTensor.map_id] at hc
      exact DFunLike.congr_fun hc.symm u)
    (fun u ↦ by
      have hc := CompletedProjectiveTensor.map_comp e₁.toContinuousLinearMap
        e₁.symm.toContinuousLinearMap e₂.toContinuousLinearMap e₂.symm.toContinuousLinearMap
      rw [show e₁.toContinuousLinearMap.comp e₁.symm.toContinuousLinearMap =
          ContinuousLinearMap.id ℂ E₂ by ext x; simp,
        show e₂.toContinuousLinearMap.comp e₂.symm.toContinuousLinearMap =
          ContinuousLinearMap.id ℂ F₂ by ext y; simp, CompletedProjectiveTensor.map_id] at hc
      exact DFunLike.congr_fun hc.symm u)

@[simp]
theorem completedProjectiveTensorCongr_toContinuousLinearMap
    (e₁ : E₁ ≃L[ℂ] E₂) (e₂ : F₁ ≃L[ℂ] F₂) :
    (completedProjectiveTensorCongr e₁ e₂).toContinuousLinearMap =
      CompletedProjectiveTensor.map e₁.toContinuousLinearMap e₂.toContinuousLinearMap := rfl

/-- Action of `completedProjectiveTensorCongr` on a pure tensor. -/
theorem completedProjectiveTensorCongr_tmul (e₁ : E₁ ≃L[ℂ] E₂) (e₂ : F₁ ≃L[ℂ] F₂)
    (x : E₁) (y : F₁) :
    completedProjectiveTensorCongr e₁ e₂ (CompletedProjectiveTensor.tmul ℂ E₁ F₁ x y) =
      CompletedProjectiveTensor.tmul ℂ E₂ F₂ (e₁ x) (e₂ y) :=
  CompletedProjectiveTensor.map_tmul e₁.toContinuousLinearMap e₂.toContinuousLinearMap x y

/-- Action of `(completedProjectiveTensorCongr e₁ e₂).symm` on a pure tensor. -/
theorem completedProjectiveTensorCongr_symm_tmul (e₁ : E₁ ≃L[ℂ] E₂) (e₂ : F₁ ≃L[ℂ] F₂)
    (x : E₂) (y : F₂) :
    (completedProjectiveTensorCongr e₁ e₂).symm (CompletedProjectiveTensor.tmul ℂ E₂ F₂ x y) =
      CompletedProjectiveTensor.tmul ℂ E₁ F₁ (e₁.symm x) (e₂.symm y) :=
  CompletedProjectiveTensor.map_tmul e₁.symm.toContinuousLinearMap e₂.symm.toContinuousLinearMap x y

end TensorCongr

/-! ### Universal bilinear lift on `CompletedProjectiveTensor` -/

section LiftBilinear

variable {E F G ι : Type*}
  [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [AddCommGroup F] [Module ℂ F] [TopologicalSpace F]
  [AddCommGroup G] [Module ℂ G] [UniformSpace G] [IsUniformAddGroup G]
  [CompleteSpace G] [T2Space G]

/-- Universal continuous linear extension of a seminorm-bounded bilinear map `B : E →ₗ[ℂ] F →ₗ[ℂ] G`
to the completed projective tensor product `CompletedProjectiveTensor ℂ E F`. -/
def liftCompletedProjectiveTensor {r : SeminormFamily ℂ G ι} (hr : WithSeminorms r)
    (B : E →ₗ[ℂ] F →ₗ[ℂ] G)
    (hB : ∀ k : ι, ∃ (p : Seminorm ℂ E) (q : Seminorm ℂ F) (C : ℝ≥0),
      Continuous p ∧ Continuous q ∧ ∀ x y, r k (B x y) ≤ (C : ℝ) * p x * q y) :
    CompletedProjectiveTensor ℂ E F →L[ℂ] G := by
  have := hr.continuousSMul; have := uniformContinuousConstSMul_of_continuousConstSMul ℂ G
  let f₀ : ProjectiveTensor ℂ E F →ₗ[ℂ] G :=
    (TensorProduct.lift B).comp (ProjectiveTensor.equiv ℂ E F).toLinearMap
  have hcont₀ : Continuous f₀ := WithSeminorms.continuous_of_isBounded
    (ProjectiveTensor.withSeminorms (𝕜 := ℂ) (E := E) (F := F)) hr f₀ fun k ↦ by
      obtain ⟨p, q, C, hp, hq, hbound⟩ := hB k
      refine ⟨{(⟨p, hp⟩, ⟨q, hq⟩)}, C, ?_⟩
      rw [Finset.sup_singleton]
      exact Seminorm.le_def.2 fun u ↦
        Seminorm.apply_lift_le_mul_projectiveTensor p q (r k) B hbound u.toTensorProduct
  exact (ContinuousLinearMap.mk f₀ hcont₀).fromCompletion

/-- Action of `liftCompletedProjectiveTensor` on a pure tensor. -/
theorem liftCompletedProjectiveTensor_tmul {r : SeminormFamily ℂ G ι} (hr : WithSeminorms r)
    (B : E →ₗ[ℂ] F →ₗ[ℂ] G)
    (hB : ∀ k : ι, ∃ (p : Seminorm ℂ E) (q : Seminorm ℂ F) (C : ℝ≥0),
      Continuous p ∧ Continuous q ∧ ∀ x y, r k (B x y) ≤ (C : ℝ) * p x * q y)
    (x : E) (y : F) :
    liftCompletedProjectiveTensor hr B hB (CompletedProjectiveTensor.tmul ℂ E F x y) = B x y := by
  have := hr.continuousSMul; have := uniformContinuousConstSMul_of_continuousConstSMul ℂ G
  simp [liftCompletedProjectiveTensor, CompletedProjectiveTensor.tmul_apply,
    ContinuousLinearMap.fromCompletion_apply_coe]

/-- Any explicit bilinear seminorm bound `r k (B x y) ≤ C * p x * q y` extends to the continuous
linear lift `liftCompletedProjectiveTensor hr B hB` against `CompletedProjectiveTensor.seminorm`. -/
theorem seminorm_liftCompletedProjectiveTensor_le {r : SeminormFamily ℂ G ι} (hr : WithSeminorms r)
    (B : E →ₗ[ℂ] F →ₗ[ℂ] G)
    (hB : ∀ k : ι, ∃ (p : Seminorm ℂ E) (q : Seminorm ℂ F) (C : ℝ≥0),
      Continuous p ∧ Continuous q ∧ ∀ x y, r k (B x y) ≤ (C : ℝ) * p x * q y)
    {k : ι} {p : Seminorm ℂ E} {q : Seminorm ℂ F} (hp : Continuous p) (hq : Continuous q) {C : ℝ}
    (hbound : ∀ x y, r k (B x y) ≤ C * p x * q y) (u : CompletedProjectiveTensor ℂ E F) :
    r k (liftCompletedProjectiveTensor hr B hB u) ≤
      C * CompletedProjectiveTensor.seminorm hp hq u := by
  have := hr.continuousSMul; have := uniformContinuousConstSMul_of_continuousConstSMul ℂ G
  induction u using UniformSpace.Completion.induction_on with
  | hp =>
    exact isClosed_le
      ((hr.continuous_seminorm k).comp (liftCompletedProjectiveTensor hr B hB).continuous)
      (continuous_const.mul (CompletedProjectiveTensor.continuous_seminorm hp hq))
  | ih a =>
    rw [CompletedProjectiveTensor.seminorm_coe,
      show liftCompletedProjectiveTensor hr B hB (a : CompletedProjectiveTensor ℂ E F) =
        TensorProduct.lift B a.toTensorProduct by
        simp [liftCompletedProjectiveTensor, ContinuousLinearMap.fromCompletion_apply_coe]]
    exact Seminorm.apply_lift_le_mul_projectiveTensor p q (r k) B hbound a.toTensorProduct

end LiftBilinear

/-! ### Separate-to-joint continuity for bilinear maps on Fréchet spaces -/

section SeparateContinuity

private lemma exists_bound_of_tendsto {f : ℕ → ℝ} {a : ℝ} (hf : Tendsto f atTop (𝓝 a)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ n, f n ≤ M := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hf.eventually (Iio_mem_nhds (lt_add_one a)))
  refine ⟨max (a + 1) 0 + ∑ i ∈ Finset.range N, |f i|,
    add_nonneg (le_max_right _ _) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _), fun n ↦ ?_⟩
  by_cases hn : N ≤ n
  · exact (hN n hn).le.trans ((le_max_left _ _).trans
      (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)))
  · push Not at hn
    exact (le_abs_self (f n)).trans <| (Finset.single_le_sum (f := fun i ↦ |f i|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_range.mpr hn)).trans
        (le_add_of_nonneg_left (le_max_right _ _))

variable {E F W ι : Type*}
  [AddCommGroup E] [Module ℂ E] [UniformSpace E] [hE : IsFrechetSpace ℂ E]
  [AddCommGroup F] [Module ℂ F] [UniformSpace F] [hF : IsFrechetSpace ℂ F]
  [AddCommGroup W] [Module ℂ W] [UniformSpace W] [IsUniformAddGroup W]

/-- **Separate continuity implies joint continuity** for bilinear maps on complex Fréchet spaces
into any locally convex space whose topology is generated by a seminorm family `r`. -/
theorem continuous_bilinear_of_separately_continuous {r : SeminormFamily ℂ W ι}
    (hr : WithSeminorms r) (B : E →ₗ[ℂ] F →ₗ[ℂ] W)
    (hleft : ∀ x : E, Continuous (B x)) (hright : ∀ y : F, Continuous (fun x ↦ B x y)) :
    Continuous (fun p : E × F ↦ B p.1 p.2) := by
  have := hE.isUniformAddGroup; have := hE.firstCountableTopology
  have := hF.isUniformAddGroup; have := hF.firstCountableTopology
  have : ContinuousSMul ℂ F := (PolynormableSpace.withSeminorms ℂ F).continuousSMul
  have : BarrelledSpace ℂ F := IsFrechetSpace.barrelledSpace
  refine continuous_iff_seqContinuous.mpr fun p p₀ hp ↦ ?_
  let x : ℕ → E := fun n ↦ (p n).1; let y : ℕ → F := fun n ↦ (p n).2
  have hx : Tendsto x atTop (𝓝 p₀.1) := (continuous_fst.tendsto p₀).comp hp
  have hy : Tendsto y atTop (𝓝 p₀.2) := (continuous_snd.tendsto p₀).comp hp
  let T : ℕ → F →L[ℂ] W := fun n ↦ ⟨B (x n), hleft (x n)⟩
  have hbdd (k : ι) (v : F) : BddAbove (Set.range fun n ↦ r k (T n v)) := by
    obtain ⟨M, _, hM⟩ := exists_bound_of_tendsto
      (((hr.continuous_seminorm k).comp (hright v)).continuousAt.tendsto.comp hx)
    exact ⟨M, by rintro _ ⟨n, rfl⟩; exact hM n⟩
  have hsup := (hr.uniformEquicontinuous_iff_bddAbove_and_continuous_iSup
    (ContinuousLinearMap.toLinearMap ∘ T)).mp (hr.banach_steinhaus hbdd)
  rw [hr.tendsto_nhds]; intro k ε hε
  obtain ⟨hbdd_k, hcont_sup⟩ := hsup k
  let qsup : Seminorm ℂ F := ⨆ n, (r k).comp ((ContinuousLinearMap.toLinearMap ∘ T) n)
  have hcont_qsup : Continuous qsup := by
    simpa only [qsup, ← Seminorm.coe_iSup_eq hbdd_k] using hcont_sup
  have hterm1 : ∀ᶠ n in atTop, qsup (y n - p₀.2) < ε / 2 :=
    (hcont_qsup.tendsto' 0 0 (map_zero _)).comp
      (by simpa only [sub_self] using hy.sub (tendsto_const_nhds (x := p₀.2)))
      |>.eventually (Iio_mem_nhds (half_pos hε))
  have hterm2 : ∀ᶠ n in atTop, r k (B (x n - p₀.1) p₀.2) < ε / 2 :=
    (((hr.continuous_seminorm k).comp (hright p₀.2)).tendsto' 0 0 (by simp)).comp
      (by simpa only [sub_self] using hx.sub (tendsto_const_nhds (x := p₀.1)))
      |>.eventually (Iio_mem_nhds (half_pos hε))
  filter_upwards [hterm1, hterm2] with n h1 h2
  change r k (B (x n) (y n) - B p₀.1 p₀.2) < ε
  rw [show B (x n) (y n) - B p₀.1 p₀.2 = B (x n) (y n - p₀.2) + B (x n - p₀.1) p₀.2 by
    simp only [map_sub, LinearMap.sub_apply]; abel]
  have hle1 : r k (B (x n) (y n - p₀.2)) ≤ qsup (y n - p₀.2) := (le_ciSup hbdd_k n) (y n - p₀.2)
  exact (map_add_le_add (r k) _ _).trans_lt (by linarith)

variable [CompleteSpace W] [T2Space W]

/-- Canonical continuous linear extension of any separately continuous bilinear map on complex
Fréchet spaces into a complete Hausdorff locally convex space `W` with `WithSeminorms r`. -/
def liftSeparatelyContinuousBilinear {r : SeminormFamily ℂ W ι} (hr : WithSeminorms r)
    (B : E →ₗ[ℂ] F →ₗ[ℂ] W) (hleft : ∀ x : E, Continuous (B x))
    (hright : ∀ y : F, Continuous (fun x ↦ B x y)) : CompletedProjectiveTensor ℂ E F →L[ℂ] W :=
  liftCompletedProjectiveTensor hr B fun k ↦ by
    have hcont := continuous_bilinear_of_separately_continuous hr B hleft hright
    have hp := PolynormableSpace.withSeminorms ℂ E; have hq := PolynormableSpace.withSeminorms ℂ F
    obtain ⟨s₁, s₂, C, hbound⟩ := TauCeti.exists_bilinearMap_seminorm_bound _ _ hp hq
      (r k) (hr.continuous_seminorm k) B hcont
    exact ⟨s₁.sup Subtype.val, s₂.sup Subtype.val, C,
      hp.continuous_finsetSup_seminorm s₁, hq.continuous_finsetSup_seminorm s₂, hbound⟩

/-- Action of `liftSeparatelyContinuousBilinear` on a pure tensor. -/
theorem liftSeparatelyContinuousBilinear_tmul {r : SeminormFamily ℂ W ι} (hr : WithSeminorms r)
    (B : E →ₗ[ℂ] F →ₗ[ℂ] W) (hleft : ∀ x : E, Continuous (B x))
    (hright : ∀ y : F, Continuous (fun x ↦ B x y)) (x : E) (y : F) :
    liftSeparatelyContinuousBilinear hr B hleft hright
      (CompletedProjectiveTensor.tmul ℂ E F x y) = B x y :=
  liftCompletedProjectiveTensor_tmul hr B _ x y

end SeparateContinuity

/-! ### Absolute seminorm summability and Grothendieck's series representation -/

section GrothendieckSeries

private lemma seminorm_sum_le {𝕜 X ι : Type*} [SeminormedRing 𝕜] [AddCommGroup X] [Module 𝕜 X]
    (p : Seminorm 𝕜 X) (f : ι → X) (s : Finset ι) : p (∑ i ∈ s, f i) ≤ ∑ i ∈ s, p (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (map_add_le_add p _ _).trans (add_le_add le_rfl ih)

/-- In a complete uniform additive group whose topology is generated by a seminorm family `p`,
absolute summability in every seminorm `p k` implies unconditional summability. -/
theorem summable_of_summable_seminorm {𝕜 X κ ι : Type*} [NormedField 𝕜]
    [AddCommGroup X] [Module 𝕜 X] [UniformSpace X] [IsUniformAddGroup X] [CompleteSpace X]
    {p : SeminormFamily 𝕜 X κ} (hp : WithSeminorms p) {f : ι → X}
    (hf : ∀ k : κ, Summable (fun n : ι ↦ p k (f n))) : Summable f := by
  classical
  rw [summable_iff_vanishing]; intro U hU
  obtain ⟨⟨S, ε⟩, hε, hSU⟩ := hp.hasBasis_zero_ball.mem_iff.mp hU
  have hvan (k : κ) : ∃ s : Finset ι, ∀ t : Finset ι, Disjoint t s → ∑ n ∈ t, p k (f n) < ε := by
    obtain ⟨s, hs⟩ := (summable_iff_vanishing.mp (hf k)) (Metric.ball 0 ε)
      (Metric.ball_mem_nhds 0 hε)
    exact ⟨s, fun t ht ↦ by
      have hmem := hs t ht
      rwa [Metric.mem_ball, Real.dist_eq, sub_zero,
        abs_of_nonneg (Finset.sum_nonneg fun n _ ↦ apply_nonneg (p k) (f n))] at hmem⟩
  choose s hs using hvan
  refine ⟨S.biUnion s, fun t ht ↦ hSU ?_⟩
  rw [Seminorm.mem_ball_zero]
  exact Seminorm.finset_sup_apply_lt hε fun k hk ↦ (seminorm_sum_le (p k) f t).trans_lt
    (hs k t (ht.mono_right (Finset.subset_biUnion_of_mem s hk)))

section BlockHelpers

private def blockStart (L : ℕ → ℕ) : ℕ → ℕ | 0 => 0 | k + 1 => blockStart L k + L k

private lemma blockStart_mono {L : ℕ → ℕ} : Monotone (blockStart L) :=
  monotone_nat_of_le_succ fun _ ↦ Nat.le_add_right _ _

private lemma id_le_blockStart {L : ℕ → ℕ} (hL : ∀ k, 0 < L k) : ∀ k, k ≤ blockStart L k
  | 0 => le_rfl
  | k + 1 => Nat.succ_le_of_lt
      (Nat.lt_of_le_of_lt (id_le_blockStart hL k) (Nat.lt_add_of_pos_right (hL k)))

private lemma sum_range_blockStart {M : Type*} [AddCommMonoid M] (L : ℕ → ℕ) (g : ℕ → M) :
    ∀ K : ℕ, ∑ n ∈ Finset.range (blockStart L K), g n =
      ∑ k ∈ Finset.range K, ∑ j : Fin (L k), g (blockStart L k + j.1)
  | 0 => by simp [blockStart]
  | K + 1 => by
    rw [blockStart, Finset.sum_range_add, sum_range_blockStart L g K, Finset.sum_range_succ,
      Fin.sum_univ_eq_sum_range (fun j ↦ g (blockStart L K + j))]

private lemma block_exists {L : ℕ → ℕ} (hL : ∀ k, 0 < L k) (n : ℕ) :
    ∃ k, n < blockStart L (k + 1) :=
  ⟨n, Nat.lt_of_lt_of_le (Nat.lt_succ_self n) (id_le_blockStart hL (n + 1))⟩

private def blockOf {L : ℕ → ℕ} (hL : ∀ k, 0 < L k) (n : ℕ) : ℕ :=
  Nat.find (block_exists hL n)

private lemma blockOf_add {L : ℕ → ℕ} (hL : ∀ k, 0 < L k) (k : ℕ) (j : Fin (L k)) :
    blockOf hL (blockStart L k + j.1) = k := by
  have hle : blockOf hL (blockStart L k + j.1) ≤ k :=
    Nat.find_min' (block_exists hL _) (by rw [blockStart]; exact Nat.add_lt_add_left j.2 _)
  by_contra hne
  have h1 : blockStart L k + j.1 < blockStart L (blockOf hL (blockStart L k + j.1) + 1) :=
    Nat.find_spec (block_exists hL _)
  have h2 := blockStart_mono (L := L) (Nat.add_one_le_iff.mpr (Nat.lt_of_le_of_ne hle hne))
  omega

private lemma blockOf_ge {L : ℕ → ℕ} (hL : ∀ k, 0 < L k) {K n : ℕ}
    (hn : blockStart L K ≤ n) : K ≤ blockOf hL n := by
  by_contra hlt; push Not at hlt
  have h1 : n < blockStart L (blockOf hL n + 1) := Nat.find_spec (block_exists hL n)
  have h2 := blockStart_mono (L := L) (Nat.add_one_le_iff.mpr hlt)
  omega

private lemma seminorm_inv_smul_le {E : Type*} [AddCommGroup E] [Module ℂ E]
    (p : Seminorm ℂ E) (k : ℕ) (a : E) {δ : ℝ} (hδ : 0 < δ) :
    p ((((2 : ℝ) ^ k * (p a + δ) : ℝ) : ℂ)⁻¹ • a) ≤ (2 : ℝ)⁻¹ ^ k := by
  have hpos : 0 < (2 : ℝ) ^ k * (p a + δ) :=
    mul_pos (by positivity) (add_pos_of_nonneg_of_pos (apply_nonneg p a) hδ)
  have hfrac : p a / (p a + δ) ≤ 1 := by
    rw [div_le_one (add_pos_of_nonneg_of_pos (apply_nonneg p a) hδ)]; linarith
  rw [map_smul_eq_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos,
    mul_inv, mul_assoc, mul_comm (p a + δ)⁻¹, ← div_eq_mul_inv, inv_pow]
  exact (mul_le_mul_of_nonneg_left hfrac (by positivity)).trans_eq (mul_one _)

private lemma tendsto_zero_of_monotone_block {E : Type*}
    [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    {p : ℕ → Seminorm ℂ E} (hp : WithSeminorms p) (hp_mono : Monotone p)
    {L : ℕ → ℕ} (hL : ∀ k, 0 < L k) {x : ℕ → E}
    (hx : ∀ n, p (blockOf hL n) (x n) ≤ (2 : ℝ)⁻¹ ^ blockOf hL n) :
    Tendsto x atTop (𝓝 0) := by
  rw [hp.tendsto_nhds]; intro m ε hε
  obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (2 : ℝ)⁻¹ < 1)).eventually
      (Iio_mem_nhds hε))
  rw [Filter.eventually_atTop]; refine ⟨blockStart L (max m K₀), fun n hn ↦ ?_⟩
  rw [sub_zero]; have hK := blockOf_ge hL hn
  exact ((hp_mono ((le_max_left m K₀).trans hK) (x n)).trans (hx n)).trans_lt
    (hK₀ _ ((le_max_right m K₀).trans hK))

private lemma grothendieck_rescale_sum_le {N : ℕ} (k : ℕ) {pa qb : Fin N → ℝ} {B : ℝ}
    (hpa : ∀ j, 0 ≤ pa j) (hqb : ∀ j, 0 ≤ qb j) (hsum : ∑ j, pa j * qb j < B) :
    ∑ j : Fin N,
        ((2 : ℝ) ^ k * (pa j + (8 : ℝ)⁻¹ ^ (k + 1) / (((N : ℝ) + 1) * (pa j + qb j + 1)))) *
        ((2 : ℝ) ^ k * (qb j + (8 : ℝ)⁻¹ ^ (k + 1) / (((N : ℝ) + 1) * (pa j + qb j + 1)))) ≤
      (4 : ℝ) ^ k * B + (2 : ℝ)⁻¹ ^ k := by
  have h4 : (2 : ℝ) ^ k * (2 : ℝ) ^ k = (4 : ℝ) ^ k := by rw [← mul_pow]; norm_num
  have h48 : (4 : ℝ) ^ k * (8 : ℝ)⁻¹ ^ k = (2 : ℝ)⁻¹ ^ k := by rw [← mul_pow]; norm_num
  have hterm (j : Fin N) :
      ((2 : ℝ) ^ k * (pa j + (8 : ℝ)⁻¹ ^ (k + 1) / (((N : ℝ) + 1) * (pa j + qb j + 1)))) *
      ((2 : ℝ) ^ k * (qb j + (8 : ℝ)⁻¹ ^ (k + 1) / (((N : ℝ) + 1) * (pa j + qb j + 1)))) ≤
      (4 : ℝ) ^ k * (pa j * qb j) + (4 : ℝ) ^ k * ((8 : ℝ)⁻¹ ^ (k + 1) / ((N : ℝ) + 1)) := by
    set δ := (8 : ℝ)⁻¹ ^ (k + 1) / (((N : ℝ) + 1) * (pa j + qb j + 1))
    have hden : (0 : ℝ) < pa j + qb j + 1 := by linarith [hpa j, hqb j]
    have hδ_pos : 0 < δ := div_pos (by positivity) (mul_pos (by positivity) hden)
    have hδ_le : δ ≤ 1 := div_le_one_of_le₀
      ((pow_le_one₀ (by positivity) (by norm_num)).trans (by nlinarith [hpa j, hqb j]))
      (mul_nonneg (by positivity) hden.le)
    have hcross : δ * (pa j + qb j + δ) ≤ (8 : ℝ)⁻¹ ^ (k + 1) / ((N : ℝ) + 1) :=
      (mul_le_mul_of_nonneg_left (show pa j + qb j + δ ≤ pa j + qb j + 1 by linarith)
        hδ_pos.le).trans_eq (by dsimp only [δ]; field_simp [hden.ne'])
    calc _ = (4 : ℝ) ^ k * (pa j * qb j) + (4 : ℝ) ^ k * (δ * (pa j + qb j + δ)) := by
            rw [← h4]; ring
      _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left hcross (by positivity))
  calc _ ≤ ∑ j : Fin N, ((4 : ℝ) ^ k * (pa j * qb j) +
            (4 : ℝ) ^ k * ((8 : ℝ)⁻¹ ^ (k + 1) / ((N : ℝ) + 1))) :=
          Finset.sum_le_sum fun j _ ↦ hterm j
    _ = (4 : ℝ) ^ k * (∑ j : Fin N, pa j * qb j) +
          ((N : ℝ) / ((N : ℝ) + 1)) * ((8 : ℝ)⁻¹ * (2 : ℝ)⁻¹ ^ k) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, pow_succ, ← h48]; ring
    _ ≤ (4 : ℝ) ^ k * B + (2 : ℝ)⁻¹ ^ k := by
        have hN : (N : ℝ) / ((N : ℝ) + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
        have hhalf : (8 : ℝ)⁻¹ * (2 : ℝ)⁻¹ ^ k ≤ (2 : ℝ)⁻¹ ^ k := by
          have : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ k := by positivity
          linarith
        exact add_le_add (mul_le_mul_of_nonneg_left hsum.le (by positivity))
          ((mul_le_of_le_one_left (by positivity) hN).trans hhalf)

private lemma exists_grothendieck_approx_diffs {E F : Type*}
    [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    [AddCommGroup F] [Module ℂ F] [TopologicalSpace F]
    {p : ℕ → Seminorm ℂ E} {q : ℕ → Seminorm ℂ F}
    (hp : WithSeminorms p) (hq : WithSeminorms q) (hp_mono : Monotone p) (hq_mono : Monotone q)
    (u : CompletedProjectiveTensor ℂ E F) :
    ∃ (uSeq w : ℕ → ProjectiveTensor ℂ E F) (B : ℕ → ℝ),
      (∀ K, ∑ k ∈ Finset.range (K + 1), w k = uSeq K) ∧
      Tendsto (fun K ↦ (uSeq K : CompletedProjectiveTensor ℂ E F)) atTop (𝓝 u) ∧
      (∀ k, ((p k).projectiveTensor (q k)) (w k).toTensorProduct < B k) ∧
      (∀ k, B (k + 1) = (8 : ℝ)⁻¹ ^ (k + 1)) := by
  let ρ : ℕ → Seminorm ℂ (CompletedProjectiveTensor ℂ E F) := fun k ↦
    CompletedProjectiveTensor.seminorm (hp.continuous_seminorm k) (hq.continuous_seminorm k)
  have hρ : WithSeminorms ρ := hp.completedProjectiveTensor_monotone hq hp_mono hq_mono
  have hρ_mono : Monotone ρ := fun _ _ hle ↦ Seminorm.completion_le_of_le _ _ fun z ↦
    Seminorm.projectiveTensor_mono (hp_mono hle) (hq_mono hle) z.toTensorProduct
  choose uSeq huSeq using fun k : ℕ ↦
    (UniformSpace.Completion.denseRange_coe (α := ProjectiveTensor ℂ E F)).exists_mem_open
      (isOpen_lt ((hρ.continuous_seminorm (k + 1)).comp (continuous_const.sub continuous_id))
        continuous_const)
      ⟨u, by change ρ (k + 1) (u - u) < (8 : ℝ)⁻¹ ^ (k + 2); rw [sub_self, map_zero]; positivity⟩
  let w : ℕ → ProjectiveTensor ℂ E F | 0 => uSeq 0 | k + 1 => uSeq (k + 1) - uSeq k
  let B : ℕ → ℝ
    | 0 => ρ 0 (uSeq 0 : CompletedProjectiveTensor ℂ E F) + 1
    | k + 1 => (8 : ℝ)⁻¹ ^ (k + 1)
  refine ⟨uSeq, w, B, ?_, ?_, ?_, fun _ ↦ rfl⟩
  · intro K; induction K with
    | zero => simp [w]
    | succ m ih => rw [Finset.sum_range_succ, ih]; simp [w]
  · rw [hρ.tendsto_nhds]; intro m ε hε
    obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp ((tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num) (by norm_num : (8 : ℝ)⁻¹ < 1)).eventually (Iio_mem_nhds hε))
    rw [Filter.eventually_atTop]; refine ⟨max m K₀, fun K hK ↦ ?_⟩
    rw [show ρ m ((uSeq K : CompletedProjectiveTensor ℂ E F) - u) =
      ρ m (u - (uSeq K : CompletedProjectiveTensor ℂ E F)) by rw [← neg_sub, map_neg_eq_map]]
    exact ((hρ_mono ((le_max_left m K₀).trans (hK.trans (Nat.le_succ K))) _).trans_lt
      (huSeq K)).trans (hK₀ (K + 2) ((le_max_right m K₀).trans (hK.trans (by omega))))
  · intro k; cases k with
    | zero =>
      change ((p 0).projectiveTensor (q 0)) (uSeq 0).toTensorProduct <
        ρ 0 (uSeq 0 : CompletedProjectiveTensor ℂ E F) + 1
      rw [← CompletedProjectiveTensor.seminorm_coe (hp.continuous_seminorm 0)
        (hq.continuous_seminorm 0)]; exact lt_add_one _
    | succ k =>
      change ((p (k + 1)).projectiveTensor (q (k + 1))) (uSeq (k + 1) - uSeq k).toTensorProduct <
        (8 : ℝ)⁻¹ ^ (k + 1)
      rw [← CompletedProjectiveTensor.seminorm_coe (hp.continuous_seminorm (k + 1))
        (hq.continuous_seminorm (k + 1)),
        show ((uSeq (k + 1) - uSeq k : ProjectiveTensor ℂ E F) : CompletedProjectiveTensor ℂ E F) =
          -(u - (uSeq (k + 1) : CompletedProjectiveTensor ℂ E F)) +
            (u - (uSeq k : CompletedProjectiveTensor ℂ E F)) by
          rw [UniformSpace.Completion.coe_sub]; abel]
      have h1 : ρ (k + 1) (-(u - (uSeq (k + 1) : CompletedProjectiveTensor ℂ E F))) <
          (8 : ℝ)⁻¹ ^ (k + 3) := by
        rw [map_neg_eq_map]; exact (hρ_mono (Nat.le_succ (k + 1)) _).trans_lt (huSeq (k + 1))
      have hpow : (8 : ℝ)⁻¹ ^ (k + 3) + (8 : ℝ)⁻¹ ^ (k + 2) < (8 : ℝ)⁻¹ ^ (k + 1) := by
        have hpos : (0 : ℝ) < (8 : ℝ)⁻¹ ^ (k + 1) := by positivity
        calc (8 : ℝ)⁻¹ ^ (k + 3) + (8 : ℝ)⁻¹ ^ (k + 2)
            = (8 : ℝ)⁻¹ ^ (k + 1) * ((8 : ℝ)⁻¹ ^ 2 + (8 : ℝ)⁻¹) := by
              rw [show k + 3 = (k + 1) + 2 from rfl, show k + 2 = (k + 1) + 1 from rfl,
                pow_add, pow_add, pow_one]; ring
          _ < (8 : ℝ)⁻¹ ^ (k + 1) * 1 := mul_lt_mul_of_pos_left (by norm_num) hpos
          _ = (8 : ℝ)⁻¹ ^ (k + 1) := mul_one _
      exact ((map_add_le_add (ρ (k + 1)) _ _).trans_lt (add_lt_add h1 (huSeq k))).trans hpow

end BlockHelpers

section FrechetSeries

variable {E F : Type*}
  [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsFrechetSpace ℂ E]
  [AddCommGroup F] [Module ℂ F] [UniformSpace F] [IsFrechetSpace ℂ F]

/-- Every series `∑ n, c n • (x n ⊗ₜ y n)` with `c ∈ ℓ¹` and null sequences `x → 0`, `y → 0`
in Fréchet spaces converges unconditionally in `CompletedProjectiveTensor ℂ E F`. -/
theorem summable_grothendieck_series {c : ℕ → ℂ} {x : ℕ → E} {y : ℕ → F}
    (hc : Summable (fun n ↦ ‖c n‖)) (hx : Tendsto x atTop (𝓝 0)) (hy : Tendsto y atTop (𝓝 0)) :
    Summable (fun n ↦ c n • CompletedProjectiveTensor.tmul ℂ E F (x n) (y n)) := by
  obtain ⟨p, hp_mono, hp⟩ := IsFrechetSpace.exists_monotone_nat (𝕜 := ℂ) (E := E)
  obtain ⟨q, hq_mono, hq⟩ := IsFrechetSpace.exists_monotone_nat (𝕜 := ℂ) (E := F)
  refine summable_of_summable_seminorm
    (hp.completedProjectiveTensor_monotone hq hp_mono hq_mono) fun k ↦ ?_
  obtain ⟨Mx, hMx0, hMx⟩ := exists_bound_of_tendsto
    (((hp.continuous_seminorm k).tendsto' 0 0 (map_zero _)).comp hx)
  obtain ⟨My, _, hMy⟩ := exists_bound_of_tendsto
    (((hq.continuous_seminorm k).tendsto' 0 0 (map_zero _)).comp hy)
  refine Summable.of_nonneg_of_le (fun _ ↦ apply_nonneg _ _) (fun n ↦ ?_)
    (hc.mul_left (Mx * My))
  rw [map_smul_eq_mul]
  calc ‖c n‖ * CompletedProjectiveTensor.seminorm (hp.continuous_seminorm k)
          (hq.continuous_seminorm k) (CompletedProjectiveTensor.tmul ℂ E F (x n) (y n))
      ≤ ‖c n‖ * (p k (x n) * q k (y n)) :=
        mul_le_mul_of_nonneg_left (CompletedProjectiveTensor.seminorm_tmul_le _ _ _ _)
          (norm_nonneg _)
    _ ≤ ‖c n‖ * (Mx * My) := mul_le_mul_of_nonneg_left
        (mul_le_mul (hMx n) (hMy n) (apply_nonneg _ _) hMx0) (norm_nonneg _)
    _ = (Mx * My) * ‖c n‖ := mul_comm _ _

private lemma grothendieck_norm_summable {N : ℕ → ℕ} {B : ℕ → ℝ}
    (hB_succ : ∀ k, B (k + 1) = (8 : ℝ)⁻¹ ^ (k + 1)) {s t : ∀ k, Fin (N k) → ℝ}
    (hs_pos : ∀ k j, 0 < s k j) (ht_pos : ∀ k j, 0 < t k j)
    (hst : ∀ k, ∑ j : Fin (N k), s k j * t k j ≤ (4 : ℝ) ^ k * B k + (2 : ℝ)⁻¹ ^ k) :
    let L : ℕ → ℕ := fun k ↦ N k + 1
    let hL : ∀ k, 0 < L k := fun k ↦ Nat.succ_pos (N k)
    let c : ℕ → ℂ := fun n ↦
      let k := blockOf hL n; let idx := n - blockStart L k
      if hidx : idx < N k then (((s k ⟨idx, hidx⟩ * t k ⟨idx, hidx⟩ : ℝ) : ℂ)) else 0
    Summable (fun n ↦ ‖c n‖) := by
  intro L hL c
  refine summable_of_sum_range_le (c := max (B 0) 0 + 4) (fun _ ↦ norm_nonneg _) fun M ↦ ?_
  have hblk (k : ℕ) : ∑ j : Fin (L k), ‖c (blockStart L k + j.1)‖ ≤
      (if k = 0 then max (B 0) 0 else 0) + 2 * (2 : ℝ)⁻¹ ^ k := by
    rw [Fin.sum_univ_castSucc, show ‖c (blockStart L k + (Fin.last (N k)).1)‖ = 0 by
      dsimp only [c]; rw [blockOf_add hL k (Fin.last (N k)), Nat.add_sub_cancel_left]; simp,
      add_zero]
    have hterm (j : Fin (N k)) : ‖c (blockStart L k + j.castSucc.1)‖ = s k j * t k j := by
      dsimp only [c]; rw [blockOf_add hL k j.castSucc, Nat.add_sub_cancel_left]
      simp only [Fin.val_castSucc, j.2, dite_true, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (mul_pos (hs_pos k j) (ht_pos k j))]
    simp_rw [hterm]
    refine (hst k).trans ?_
    cases k with
    | zero => simp; linarith [le_max_left (B 0) 0]
    | succ m =>
      have h48 : (4 : ℝ) ^ (m + 1) * (8 : ℝ)⁻¹ ^ (m + 1) = (2 : ℝ)⁻¹ ^ (m + 1) := by
        rw [← mul_pow]; norm_num
      simp only [Nat.succ_ne_zero, ite_false, hB_succ, h48]; linarith
  calc ∑ n ∈ Finset.range M, ‖c n‖
      ≤ ∑ n ∈ Finset.range (blockStart L M), ‖c n‖ :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (id_le_blockStart hL M))
          fun _ _ _ ↦ norm_nonneg _
    _ = ∑ k ∈ Finset.range M, ∑ j : Fin (L k), ‖c (blockStart L k + j.1)‖ :=
        sum_range_blockStart L (fun n ↦ ‖c n‖) M
    _ ≤ (∑ k ∈ Finset.range M, if k = 0 then max (B 0) 0 else 0) +
          2 * ∑ k ∈ Finset.range M, (2 : ℝ)⁻¹ ^ k := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]; exact Finset.sum_le_sum fun k _ ↦ hblk k
    _ ≤ max (B 0) 0 + 4 := by
        have h0 : (∑ k ∈ Finset.range M, if k = 0 then max (B 0) 0 else 0) ≤ max (B 0) 0 := by
          cases M with | zero => simp | succ m => rw [Finset.sum_ite_eq']; simp [Finset.mem_range]
        have hg : ∑ k ∈ Finset.range M, (2 : ℝ)⁻¹ ^ k ≤ 2 := by
          rw [geom_sum_eq (by norm_num : (2 : ℝ)⁻¹ ≠ 1) M]
          have hpow : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ M := by positivity
          have hrew : ((2 : ℝ)⁻¹ ^ M - 1) / ((2 : ℝ)⁻¹ - 1) = 2 - 2 * (2 : ℝ)⁻¹ ^ M := by ring
          linarith
        linarith

/-- **Grothendieck's series representation** (`[Scha, Ch. III, 6.4]`): every element `u` of the
completed projective tensor product of two complex Fréchet spaces `E` and `F` admits an
unconditional expansion `u = ∑' n, c n • (x n ⊗ₜ y n)` with `∑' n, ‖c n‖ < ∞`, `x n → 0`,
and `y n → 0`. -/
theorem exists_grothendieck_series (u : CompletedProjectiveTensor ℂ E F) :
    ∃ (c : ℕ → ℂ) (x : ℕ → E) (y : ℕ → F),
      Summable (fun n ↦ ‖c n‖) ∧ Tendsto x atTop (𝓝 0) ∧ Tendsto y atTop (𝓝 0) ∧
        HasSum (fun n ↦ c n • CompletedProjectiveTensor.tmul ℂ E F (x n) (y n)) u := by
  classical
  obtain ⟨p, hp_mono, hp⟩ := IsFrechetSpace.exists_monotone_nat (𝕜 := ℂ) (E := E)
  obtain ⟨q, hq_mono, hq⟩ := IsFrechetSpace.exists_monotone_nat (𝕜 := ℂ) (E := F)
  obtain ⟨uSeq, w, B, hw_sum, htend_u, hw_lt, hB_succ⟩ :=
    exists_grothendieck_approx_diffs hp hq hp_mono hq_mono u
  choose N a b hab_eq hab_sum using fun k ↦
    Seminorm.exists_sum_tmul_eq_of_projectiveTensor_lt (hw_lt k)
  let δ (k : ℕ) (j : Fin (N k)) : ℝ :=
    (8 : ℝ)⁻¹ ^ (k + 1) / (((N k : ℝ) + 1) * (p k (a k j) + q k (b k j) + 1))
  have hδ_pos (k : ℕ) (j : Fin (N k)) : 0 < δ k j :=
    div_pos (by positivity) (mul_pos (by positivity)
      (by linarith [apply_nonneg (p k) (a k j), apply_nonneg (q k) (b k j)]))
  let s (k : ℕ) (j : Fin (N k)) : ℝ := (2 : ℝ) ^ k * (p k (a k j) + δ k j)
  let t (k : ℕ) (j : Fin (N k)) : ℝ := (2 : ℝ) ^ k * (q k (b k j) + δ k j)
  have hs_pos (k : ℕ) (j : Fin (N k)) : 0 < s k j :=
    mul_pos (by positivity) (add_pos_of_nonneg_of_pos (apply_nonneg _ _) (hδ_pos k j))
  have ht_pos (k : ℕ) (j : Fin (N k)) : 0 < t k j :=
    mul_pos (by positivity) (add_pos_of_nonneg_of_pos (apply_nonneg _ _) (hδ_pos k j))
  let L : ℕ → ℕ := fun k ↦ N k + 1
  have hL : ∀ k, 0 < L k := fun k ↦ Nat.succ_pos (N k)
  let c : ℕ → ℂ := fun n ↦
    let k := blockOf hL n; let idx := n - blockStart L k
    if hidx : idx < N k then (((s k ⟨idx, hidx⟩ * t k ⟨idx, hidx⟩ : ℝ) : ℂ)) else 0
  let x : ℕ → E := fun n ↦
    let k := blockOf hL n; let idx := n - blockStart L k
    if hidx : idx < N k then ((s k ⟨idx, hidx⟩ : ℂ)⁻¹) • a k ⟨idx, hidx⟩ else 0
  let y : ℕ → F := fun n ↦
    let k := blockOf hL n; let idx := n - blockStart L k
    if hidx : idx < N k then ((t k ⟨idx, hidx⟩ : ℂ)⁻¹) • b k ⟨idx, hidx⟩ else 0
  have hc_sum : Summable (fun n ↦ ‖c n‖) :=
    grothendieck_norm_summable hB_succ hs_pos ht_pos fun k ↦
      grothendieck_rescale_sum_le k (fun _ ↦ apply_nonneg _ _) (fun _ ↦ apply_nonneg _ _)
        (hab_sum k)
  have hx_tend : Tendsto x atTop (𝓝 0) := tendsto_zero_of_monotone_block hp hp_mono hL fun n ↦ by
    dsimp only [x]; split_ifs with hidx
    · exact seminorm_inv_smul_le (p (blockOf hL n)) (blockOf hL n) _ (hδ_pos _ _)
    · simp only [map_zero]; positivity
  have hy_tend : Tendsto y atTop (𝓝 0) := tendsto_zero_of_monotone_block hq hq_mono hL fun n ↦ by
    dsimp only [y]; split_ifs with hidx
    · exact seminorm_inv_smul_le (q (blockOf hL n)) (blockOf hL n) _ (hδ_pos _ _)
    · simp only [map_zero]; positivity
  refine ⟨c, x, y, hc_sum, hx_tend, hy_tend, ?_⟩
  let f : ℕ → CompletedProjectiveTensor ℂ E F :=
    fun n ↦ c n • CompletedProjectiveTensor.tmul ℂ E F (x n) (y n)
  have hhas : HasSum f (∑' n, f n) := (summable_grothendieck_series hc_sum hx_tend hy_tend).hasSum
  have hblock_eq (k : ℕ) : ∑ j : Fin (L k), f (blockStart L k + j.1) =
      (w k : CompletedProjectiveTensor ℂ E F) := by
    rw [Fin.sum_univ_castSucc, show f (blockStart L k + (Fin.last (N k)).1) = 0 by
      dsimp only [f, c]; rw [blockOf_add hL k (Fin.last (N k)), Nat.add_sub_cancel_left]; simp,
      add_zero]
    have hterm (j : Fin (N k)) : f (blockStart L k + j.castSucc.1) =
        CompletedProjectiveTensor.tmul ℂ E F (a k j) (b k j) := by
      have hsne : (s k j : ℂ) ≠ 0 := by exact_mod_cast (hs_pos k j).ne'
      have htne : (t k j : ℂ) ≠ 0 := by exact_mod_cast (ht_pos k j).ne'
      dsimp only [f, c, x, y]; rw [blockOf_add hL k j.castSucc, Nat.add_sub_cancel_left]
      simp only [Fin.val_castSucc, j.2, dite_true, Fin.eta, map_smul, LinearMap.smul_apply,
        smul_smul, Complex.ofReal_mul]
      rw [show (s k j : ℂ) * (t k j : ℂ) * ((t k j : ℂ)⁻¹ * (s k j : ℂ)⁻¹) = 1 by
        field_simp [hsne, htne], one_smul]
    simp_rw [hterm, CompletedProjectiveTensor.tmul_apply]
    change ∑ j : Fin (N k), UniformSpace.Completion.toCompl (α := ProjectiveTensor ℂ E F)
        (ProjectiveTensor.tmul ℂ E F (a k j) (b k j)) =
      UniformSpace.Completion.toCompl (α := ProjectiveTensor ℂ E F) (w k)
    rw [← map_sum (UniformSpace.Completion.toCompl (α := ProjectiveTensor ℂ E F))]
    congr 1; apply ProjectiveTensor.ext; rw [← ProjectiveTensor.equiv_apply, map_sum]
    simpa only [ProjectiveTensor.equiv_apply, ProjectiveTensor.tmul_apply] using hab_eq k
  have hpartial (K : ℕ) : ∑ n ∈ Finset.range (blockStart L (K + 1)), f n =
      (uSeq K : CompletedProjectiveTensor ℂ E F) := by
    rw [sum_range_blockStart L f (K + 1)]; simp_rw [hblock_eq]
    change ∑ k ∈ Finset.range (K + 1), UniformSpace.Completion.toCompl
        (α := ProjectiveTensor ℂ E F) (w k) =
      UniformSpace.Completion.toCompl (α := ProjectiveTensor ℂ E F) (uSeq K)
    rw [← map_sum (UniformSpace.Completion.toCompl (α := ProjectiveTensor ℂ E F)), hw_sum K]
  have htend_v : Tendsto (fun K ↦ (uSeq K : CompletedProjectiveTensor ℂ E F))
      atTop (𝓝 (∑' n, f n)) := by
    simpa only [Function.comp_def, hpartial] using hhas.tendsto_sum_nat.comp
      (tendsto_atTop_mono (fun K ↦ id_le_blockStart hL (K + 1)) (tendsto_add_atTop_nat 1))
  exact (tendsto_nhds_unique htend_v htend_u) ▸ hhas

end FrechetSeries

/-- Pushing a Grothendieck tensor series forward along any continuous linear map
`T : CompletedProjectiveTensor ℂ E F →L[ℂ] W`. -/
theorem hasSum_map_grothendieck_series {E F W : Type*}
    [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    [AddCommGroup F] [Module ℂ F] [TopologicalSpace F]
    [AddCommGroup W] [Module ℂ W] [TopologicalSpace W]
    {c : ℕ → ℂ} {x : ℕ → E} {y : ℕ → F} {u : CompletedProjectiveTensor ℂ E F}
    (hu : HasSum (fun n ↦ c n • CompletedProjectiveTensor.tmul ℂ E F (x n) (y n)) u)
    (T : CompletedProjectiveTensor ℂ E F →L[ℂ] W) :
    HasSum (fun n ↦ c n • T (CompletedProjectiveTensor.tmul ℂ E F (x n) (y n))) (T u) := by
  simpa only [Function.comp_def, LinearMap.toAddMonoidHom_coe, ContinuousLinearMap.coe_coe,
    map_smul] using hu.map T.toLinearMap.toAddMonoidHom T.continuous

end GrothendieckSeries

/-! ### Coordinate map `θ : RapidDecaySeq Γ ⊗̂_π V →L[ℂ] (Γ → V)` and Schauder expansion -/

section RapidDecayTensor

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [UniformSpace V] [IsUniformAddGroup V]
  [CompleteSpace V] [T2Space V] [ContinuousSMul ℂ V] [LocallyConvexSpace ℂ V]

section CoordinateMap

variable {Γ : Type*} [CommGroup Γ] [Group.FG Γ]

/-- The `γ`-th coordinate functional `CompletedProjectiveTensor ℂ (RapidDecaySeq Γ) V →L[ℂ] V`,
sending a pure tensor `c ⊗ₜ v` to `c γ • v`. -/
def rapidDecayTensorCoord (γ : Γ) : CompletedProjectiveTensor ℂ (RapidDecaySeq Γ) V →L[ℂ] V :=
  liftCompletedProjectiveTensor
    (r := (Subtype.val : {q : Seminorm ℂ V // Continuous q} → Seminorm ℂ V))
    (by
      let _ : Module ℝ V := Module.compHom V (algebraMap ℝ ℂ)
      have : IsScalarTower ℝ ℂ V := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
      have : ContinuousSMul ℝ V := IsScalarTower.continuousSMul ℂ
      have : PolynormableSpace ℂ V := LocallyConvexSpace.toPolynormableSpace
      exact PolynormableSpace.withSeminorms ℂ V)
    ((LinearMap.lsmul ℂ V).comp (RapidDecaySeq.evalCLM γ).toLinearMap)
    fun q ↦ ⟨RapidDecaySeq.seminorm 0, q.1, 1, RapidDecaySeq.withSeminorms.continuous_seminorm 0,
      q.2, fun c v ↦ by
        change q.1 (c γ • v) ≤ (1 : ℝ≥0) * RapidDecaySeq.seminorm 0 c * q.1 v
        rw [map_smul_eq_mul, NNReal.coe_one, one_mul]
        exact mul_le_mul_of_nonneg_right
          (by simpa only [pow_zero, one_mul] using RapidDecaySeq.weight_mul_norm_le_seminorm 0 c γ)
          (apply_nonneg q.1 v)⟩

/-- Evaluation of `rapidDecayTensorCoord γ` on a pure tensor `c ⊗ₜ v`. -/
theorem rapidDecayTensorCoord_tmul (γ : Γ) (c : RapidDecaySeq Γ) (v : V) :
    rapidDecayTensorCoord γ (CompletedProjectiveTensor.tmul ℂ (RapidDecaySeq Γ) V c v) =
      c γ • v :=
  liftCompletedProjectiveTensor_tmul _ _ _ c v

/-- Polynomial-weight seminorm estimate for the `γ`-th coordinate of any tensor
`u : CompletedProjectiveTensor ℂ (RapidDecaySeq Γ) V`. -/
theorem weight_mul_seminorm_rapidDecayTensorCoord_le {q : Seminorm ℂ V} (hq : Continuous q)
    (k : ℕ) (u : CompletedProjectiveTensor ℂ (RapidDecaySeq Γ) V) (γ : Γ) :
    (1 + (fgWordLen Γ γ : ℝ)) ^ k * q (rapidDecayTensorCoord γ u) ≤
      CompletedProjectiveTensor.seminorm
        (RapidDecaySeq.withSeminorms.continuous_seminorm k) hq u := by
  set w : ℝ := (1 + (fgWordLen Γ γ : ℝ)) ^ k
  have hw_pos : 0 < w := by positivity
  have hle : q (rapidDecayTensorCoord γ u) ≤ w⁻¹ * CompletedProjectiveTensor.seminorm
      (RapidDecaySeq.withSeminorms.continuous_seminorm k) hq u :=
    seminorm_liftCompletedProjectiveTensor_le
      (r := (Subtype.val : {q : Seminorm ℂ V // Continuous q} → Seminorm ℂ V)) _ _ _
      (k := ⟨q, hq⟩) (RapidDecaySeq.withSeminorms.continuous_seminorm k) hq (C := w⁻¹)
      (fun c v ↦ by
        change q (c γ • v) ≤ w⁻¹ * RapidDecaySeq.seminorm k c * q v
        rw [map_smul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by
          rw [← div_eq_inv_mul, le_div_iff₀ hw_pos, mul_comm]
          exact RapidDecaySeq.weight_mul_norm_le_seminorm k c γ) (apply_nonneg q v)) u
  exact (mul_le_mul_of_nonneg_left hle hw_pos.le).trans_eq (mul_inv_cancel_left₀ hw_pos.ne' _)

/-- The canonical coordinate map
`θ : CompletedProjectiveTensor ℂ (RapidDecaySeq Γ) V →L[ℂ] (Γ → V)`. -/
def rapidDecayTensorTheta : CompletedProjectiveTensor ℂ (RapidDecaySeq Γ) V →L[ℂ] (Γ → V) :=
  ContinuousLinearMap.pi fun γ ↦ rapidDecayTensorCoord γ

@[simp]
theorem rapidDecayTensorTheta_apply (u : CompletedProjectiveTensor ℂ (RapidDecaySeq Γ) V) (γ : Γ) :
    rapidDecayTensorTheta u γ = rapidDecayTensorCoord γ u := rfl

/-- Evaluation of `rapidDecayTensorTheta` on a pure tensor `c ⊗ₜ v`. -/
theorem rapidDecayTensorTheta_tmul (c : RapidDecaySeq Γ) (v : V) (γ : Γ) :
    rapidDecayTensorTheta (CompletedProjectiveTensor.tmul ℂ (RapidDecaySeq Γ) V c v) γ =
      c γ • v := by
  rw [rapidDecayTensorTheta_apply, rapidDecayTensorCoord_tmul]

private lemma seminorm_single_le (k : ℕ) (γ : Γ) :
    RapidDecaySeq.seminorm k (RapidDecaySeq.single γ) ≤ (1 + (fgWordLen Γ γ : ℝ)) ^ k := by
  classical
  refine (RapidDecaySeq.seminorm_le_iff k _).mpr fun x ↦ ?_
  rw [RapidDecaySeq.single_apply]
  by_cases hx : x = γ
  · subst hx; simp
  · simp only [hx, ite_false, norm_zero, mul_zero]; positivity

private lemma summable_seminorm_tmul_single_coord
    {p : Seminorm ℂ (RapidDecaySeq Γ)} (hp : Continuous p) {q : Seminorm ℂ V} (hq : Continuous q) :
    ∃ (k : ℕ) (M : ℝ), 0 ≤ M ∧ (∀ w : CompletedProjectiveTensor ℂ (RapidDecaySeq Γ) V,
      Summable (fun γ : Γ ↦ CompletedProjectiveTensor.seminorm hp hq
        (CompletedProjectiveTensor.tmul ℂ (RapidDecaySeq Γ) V
          (RapidDecaySeq.single γ) (rapidDecayTensorCoord γ w))) ∧
      ∑' γ : Γ, CompletedProjectiveTensor.seminorm hp hq
        (CompletedProjectiveTensor.tmul ℂ (RapidDecaySeq Γ) V
          (RapidDecaySeq.single γ) (rapidDecayTensorCoord γ w)) ≤
        M * CompletedProjectiveTensor.seminorm
          (RapidDecaySeq.withSeminorms.continuous_seminorm k) hq w) := by
  obtain ⟨s, C, -, hs⟩ := Seminorm.bound_of_continuous RapidDecaySeq.withSeminorms p hp
  let k₀ : ℕ := s.sup id
  have hp_le (c : RapidDecaySeq Γ) : p c ≤ (C : ℝ) * RapidDecaySeq.seminorm k₀ c :=
    (hs c).trans (mul_le_mul_of_nonneg_left
      ((Finset.sup_le fun i hi ↦ RapidDecaySeq.monotone_seminorm
        (Finset.le_sup (f := id) hi)) c) C.coe_nonneg)
  obtain ⟨d, hsum⟩ := summable_one_add_fgWordLen_pow_inv Γ
  refine ⟨k₀ + d, (C : ℝ) * ∑' γ : Γ, ((1 + (fgWordLen Γ γ : ℝ)) ^ d)⁻¹,
    mul_nonneg C.coe_nonneg (tsum_nonneg fun _ ↦ by positivity), fun w ↦ ?_⟩
  let N := CompletedProjectiveTensor.seminorm
    (RapidDecaySeq.withSeminorms.continuous_seminorm (k₀ + d)) hq w
  have hpt (γ : Γ) : CompletedProjectiveTensor.seminorm hp hq
      (CompletedProjectiveTensor.tmul ℂ (RapidDecaySeq Γ) V
        (RapidDecaySeq.single γ) (rapidDecayTensorCoord γ w)) ≤
      ((C : ℝ) * N) * ((1 + (fgWordLen Γ γ : ℝ)) ^ d)⁻¹ := by
    have hq_le : (1 + (fgWordLen Γ γ : ℝ)) ^ k₀ * q (rapidDecayTensorCoord γ w) ≤
        N * ((1 + (fgWordLen Γ γ : ℝ)) ^ d)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      calc _ = (1 + (fgWordLen Γ γ : ℝ)) ^ (k₀ + d) * q (rapidDecayTensorCoord γ w) := by
              rw [pow_add]; ring
        _ ≤ N := weight_mul_seminorm_rapidDecayTensorCoord_le hq (k₀ + d) w γ
    calc _ ≤ p (RapidDecaySeq.single γ) * q (rapidDecayTensorCoord γ w) :=
          CompletedProjectiveTensor.seminorm_tmul_le hp hq _ _
      _ ≤ ((C : ℝ) * (1 + (fgWordLen Γ γ : ℝ)) ^ k₀) * q (rapidDecayTensorCoord γ w) :=
          mul_le_mul_of_nonneg_right
            ((hp_le _).trans (mul_le_mul_of_nonneg_left (seminorm_single_le k₀ γ) C.coe_nonneg))
            (apply_nonneg q _)
      _ = (C : ℝ) * ((1 + (fgWordLen Γ γ : ℝ)) ^ k₀ * q (rapidDecayTensorCoord γ w)) := by ring
      _ ≤ (C : ℝ) * (N * ((1 + (fgWordLen Γ γ : ℝ)) ^ d)⁻¹) :=
          mul_le_mul_of_nonneg_left hq_le C.coe_nonneg
      _ = _ := by ring
  have hsumm := Summable.of_nonneg_of_le (fun _ ↦ apply_nonneg _ _) hpt (hsum.mul_left _)
  exact ⟨hsumm, (hsumm.tsum_le_tsum hpt (hsum.mul_left _)).trans_eq (by rw [tsum_mul_left]; ring)⟩

/-- **Unconditional Schauder basis expansion** in `CompletedProjectiveTensor ℂ (RapidDecaySeq Γ) V`
for any complete Hausdorff locally convex space `V` over `ℂ`. -/
theorem hasSum_tmul_single_rapidDecayTensorCoord
    (u : CompletedProjectiveTensor ℂ (RapidDecaySeq Γ) V) :
    HasSum (fun γ : Γ ↦ CompletedProjectiveTensor.tmul ℂ (RapidDecaySeq Γ) V
      (RapidDecaySeq.single γ) (rapidDecayTensorCoord γ u)) u := by
  let ιT := CompletedProjectiveTensor.tmul ℂ (RapidDecaySeq Γ) V
  have hcomp : WithSeminorms (fun pq :
      {p : Seminorm ℂ (RapidDecaySeq Γ) // Continuous p} × {q : Seminorm ℂ V // Continuous q} ↦
      CompletedProjectiveTensor.seminorm pq.1.2 pq.2.2) :=
    (ProjectiveTensor.withSeminorms (𝕜 := ℂ) (E := RapidDecaySeq Γ) (F := V)).completion
  have hsumm (w : CompletedProjectiveTensor ℂ (RapidDecaySeq Γ) V) :
      Summable (fun γ : Γ ↦ ιT (RapidDecaySeq.single γ) (rapidDecayTensorCoord γ w)) :=
    summable_of_summable_seminorm hcomp fun pq ↦
      ((summable_seminorm_tmul_single_coord (Γ := Γ) (V := V)
        pq.1.2 pq.2.2).choose_spec.choose_spec.2 w).1
  let f : CompletedProjectiveTensor ℂ (RapidDecaySeq Γ) V →ₗ[ℂ]
      CompletedProjectiveTensor ℂ (RapidDecaySeq Γ) V :=
    { toFun := fun w ↦ ∑' γ : Γ, ιT (RapidDecaySeq.single γ) (rapidDecayTensorCoord γ w)
      map_add' := fun w₁ w₂ ↦ by
        simpa only [map_add] using ((hsumm w₁).hasSum.add (hsumm w₂).hasSum).tsum_eq
      map_smul' := fun a w ↦ by
        have h := (hsumm w).hasSum.map (LinearMap.lsmul ℂ _ a).toAddMonoidHom
          (continuous_const_smul a)
        simpa only [Function.comp_def, LinearMap.toAddMonoidHom_coe, LinearMap.lsmul_apply,
          map_smul, RingHom.id_apply] using h.tsum_eq }
  have hf_cont : Continuous f := WithSeminorms.continuous_of_isBounded hcomp hcomp f fun pq ↦ by
    obtain ⟨k, M, hM0, hbound⟩ :=
      summable_seminorm_tmul_single_coord (Γ := Γ) (V := V) pq.1.2 pq.2.2
    refine ⟨{(⟨RapidDecaySeq.seminorm k, RapidDecaySeq.withSeminorms.continuous_seminorm k⟩, pq.2)},
      M.toNNReal, fun w ↦ ?_⟩
    simp only [Seminorm.comp_apply, Finset.sup_singleton, smul_apply, NNReal.smul_def,
      smul_eq_mul, Real.coe_toNNReal M hM0]
    have htend := ((CompletedProjectiveTensor.continuous_seminorm pq.1.2 pq.2.2).tendsto (f w)).comp
      (hsumm w).hasSum
    exact (le_of_tendsto' htend fun s ↦ (seminorm_sum_le _ _ s).trans
      ((hbound w).1.sum_le_tsum s fun _ _ ↦ apply_nonneg _ _)).trans (hbound w).2
  let T : CompletedProjectiveTensor ℂ (RapidDecaySeq Γ) V →L[ℂ]
      CompletedProjectiveTensor ℂ (RapidDecaySeq Γ) V := ⟨f, hf_cont⟩
  have hT_id : T = ContinuousLinearMap.id ℂ _ :=
    CompletedProjectiveTensor.continuousLinearMap_ext fun c v ↦ by
      have hcont_left : Continuous (fun a : RapidDecaySeq Γ ↦ ιT a v) :=
        (UniformSpace.Completion.continuous_coe (ProjectiveTensor ℂ (RapidDecaySeq Γ) V)).comp
          (ProjectiveTensor.continuous_tmul_left (𝕜 := ℂ) (E := RapidDecaySeq Γ) (F := V) v)
      have hsum_tmul : HasSum (fun γ : Γ ↦ ιT (RapidDecaySeq.single γ) (c γ • v)) (ιT c v) := by
        refine ((RapidDecaySeq.hasSum_single c).map (ιT.flip v).toAddMonoidHom
          hcont_left).congr_fun fun γ ↦ ?_
        change ιT (RapidDecaySeq.single γ) (c γ • v) = ιT (c γ • RapidDecaySeq.single γ) v
        simp only [map_smul, LinearMap.smul_apply]
      change ∑' γ : Γ, ιT (RapidDecaySeq.single γ) (rapidDecayTensorCoord γ (ιT c v)) = ιT c v
      dsimp only [ιT]; simp_rw [rapidDecayTensorCoord_tmul]
      exact hsum_tmul.tsum_eq
  have hTu : ∑' γ : Γ, ιT (RapidDecaySeq.single γ) (rapidDecayTensorCoord γ u) = u :=
    DFunLike.congr_fun hT_id u
  have hu := (hsumm u).hasSum; rwa [hTu] at hu

/-- The canonical coordinate map
`rapidDecayTensorTheta : CompletedProjectiveTensor ℂ (RapidDecaySeq Γ) V →L[ℂ] (Γ → V)`
is injective. -/
theorem injective_rapidDecayTensorTheta :
    Function.Injective (rapidDecayTensorTheta (Γ := Γ) (V := V)) := fun u₁ u₂ h ↦ by
  have h1 := hasSum_tmul_single_rapidDecayTensorCoord u₁
  simp_rw [show ∀ γ : Γ, rapidDecayTensorCoord γ u₁ = rapidDecayTensorCoord γ u₂ from
    fun γ ↦ congr_fun h γ] at h1
  exact h1.unique (hasSum_tmul_single_rapidDecayTensorCoord u₂)

/-- Evaluating a Grothendieck series in `CompletedProjectiveTensor ℂ (RapidDecaySeq Γ) V` at any
coordinate `γ : Γ`. -/
theorem hasSum_rapidDecayTensorTheta_of_grothendieck_series {c : ℕ → ℂ}
    {h : ℕ → RapidDecaySeq Γ} {v : ℕ → V} {u : CompletedProjectiveTensor ℂ (RapidDecaySeq Γ) V}
    (hu : HasSum (fun n ↦ c n • CompletedProjectiveTensor.tmul ℂ (RapidDecaySeq Γ) V (h n) (v n)) u)
    (γ : Γ) :
    HasSum (fun n ↦ (c n * h n γ) • v n) (rapidDecayTensorTheta u γ) := by
  rw [rapidDecayTensorTheta_apply]
  simpa only [rapidDecayTensorCoord_tmul, smul_smul] using
    hasSum_map_grothendieck_series hu (rapidDecayTensorCoord γ)

end CoordinateMap

section Naturality

/-- Naturality of `rapidDecayTensorCoord` with respect to a continuous linear map `T : V →L[ℂ] W`
on the second tensor factor. -/
theorem rapidDecayTensorCoord_map_id_left {Γ W : Type*} [CommGroup Γ] [Group.FG Γ]
    [AddCommGroup W] [Module ℂ W] [UniformSpace W] [IsUniformAddGroup W]
    [CompleteSpace W] [T2Space W] [ContinuousSMul ℂ W] [LocallyConvexSpace ℂ W]
    (T : V →L[ℂ] W) (γ : Γ) (u : CompletedProjectiveTensor ℂ (RapidDecaySeq Γ) V) :
    rapidDecayTensorCoord γ
        (CompletedProjectiveTensor.map (ContinuousLinearMap.id ℂ (RapidDecaySeq Γ)) T u) =
      T (rapidDecayTensorCoord γ u) := by
  have hclm : (rapidDecayTensorCoord γ).comp
      (CompletedProjectiveTensor.map (ContinuousLinearMap.id ℂ (RapidDecaySeq Γ)) T) =
      T.comp (rapidDecayTensorCoord γ) :=
    CompletedProjectiveTensor.continuousLinearMap_ext fun c v ↦ by
      simp only [ContinuousLinearMap.comp_apply, CompletedProjectiveTensor.map_tmul,
        ContinuousLinearMap.id_apply, rapidDecayTensorCoord_tmul, map_smul]
  exact DFunLike.congr_fun hclm u

/-- Naturality of `rapidDecayTensorCoord` on elements of `Γ₁` under extension by zero along a
subgroup inclusion `h : Γ₁ ≤ Γ₂`. -/
theorem rapidDecayTensorCoord_map_extendByZero_mem {A : Type*} [CommGroup A]
    {Γ₁ Γ₂ : Subgroup A} [Group.FG Γ₁] [Group.FG Γ₂] (h : Γ₁ ≤ Γ₂) (γ : Γ₁)
    (u : CompletedProjectiveTensor ℂ (RapidDecaySeq Γ₁) V) :
    rapidDecayTensorCoord ⟨γ.1, h γ.2⟩
        (CompletedProjectiveTensor.map (RapidDecaySeq.extendByZeroCLM h)
          (ContinuousLinearMap.id ℂ V) u) =
      rapidDecayTensorCoord γ u := by
  let γ₂ : Γ₂ := ⟨γ.1, h γ.2⟩
  have hclm : (rapidDecayTensorCoord γ₂).comp
      (CompletedProjectiveTensor.map (RapidDecaySeq.extendByZeroCLM h)
        (ContinuousLinearMap.id ℂ V)) = rapidDecayTensorCoord γ :=
    CompletedProjectiveTensor.continuousLinearMap_ext fun c v ↦ by
      simp only [ContinuousLinearMap.comp_apply, CompletedProjectiveTensor.map_tmul,
        ContinuousLinearMap.id_apply, rapidDecayTensorCoord_tmul, γ₂,
        RapidDecaySeq.extendByZeroCLM_apply_mem]
  exact DFunLike.congr_fun hclm u

/-- Vanishing of `rapidDecayTensorCoord` outside `Γ₁` under extension by zero along a subgroup
inclusion `h : Γ₁ ≤ Γ₂`. -/
theorem rapidDecayTensorCoord_map_extendByZero_notMem {A : Type*} [CommGroup A]
    {Γ₁ Γ₂ : Subgroup A} [Group.FG Γ₁] [Group.FG Γ₂] (h : Γ₁ ≤ Γ₂) {γ : Γ₂} (hγ : γ.1 ∉ Γ₁)
    (u : CompletedProjectiveTensor ℂ (RapidDecaySeq Γ₁) V) :
    rapidDecayTensorCoord γ
        (CompletedProjectiveTensor.map (RapidDecaySeq.extendByZeroCLM h)
          (ContinuousLinearMap.id ℂ V) u) = 0 := by
  have hclm : (rapidDecayTensorCoord γ).comp
      (CompletedProjectiveTensor.map (RapidDecaySeq.extendByZeroCLM h)
        (ContinuousLinearMap.id ℂ V)) = 0 :=
    CompletedProjectiveTensor.continuousLinearMap_ext fun c v ↦ by
      simp only [ContinuousLinearMap.comp_apply, CompletedProjectiveTensor.map_tmul,
        ContinuousLinearMap.id_apply, rapidDecayTensorCoord_tmul,
        RapidDecaySeq.extendByZeroCLM_apply_notMem h c hγ, zero_smul, zero_apply]
  exact DFunLike.congr_fun hclm u

/-- Naturality of `rapidDecayTensorCoord` under group-isomorphism transport
`RapidDecaySeq.congrMulEquiv e`. -/
theorem rapidDecayTensorCoord_map_congrMulEquiv {Γ₁ Γ₂ : Type*}
    [CommGroup Γ₁] [Group.FG Γ₁] [CommGroup Γ₂] [Group.FG Γ₂] (e : Γ₁ ≃* Γ₂) (γ : Γ₂)
    (u : CompletedProjectiveTensor ℂ (RapidDecaySeq Γ₁) V) :
    rapidDecayTensorCoord γ
        (CompletedProjectiveTensor.map (RapidDecaySeq.congrMulEquiv e).toContinuousLinearMap
          (ContinuousLinearMap.id ℂ V) u) =
      rapidDecayTensorCoord (e.symm γ) u := by
  have hclm : (rapidDecayTensorCoord γ).comp
      (CompletedProjectiveTensor.map (RapidDecaySeq.congrMulEquiv e).toContinuousLinearMap
        (ContinuousLinearMap.id ℂ V)) = rapidDecayTensorCoord (e.symm γ) :=
    CompletedProjectiveTensor.continuousLinearMap_ext fun c v ↦ by
      simp only [ContinuousLinearMap.comp_apply, CompletedProjectiveTensor.map_tmul,
        ContinuousLinearMap.id_apply, ContinuousLinearEquiv.coe_coe, rapidDecayTensorCoord_tmul,
        RapidDecaySeq.congrMulEquiv_apply]
  exact DFunLike.congr_fun hclm u

end Naturality

end RapidDecayTensor

end HarmonicAnalysis.SchwartzBruhat
