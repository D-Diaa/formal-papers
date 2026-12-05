module

public import PaperLib.KnotTheory.Slice.RibbonConcordance
public import Mathlib.Topology.Homotopy.Basic
public import TauCeti.Geometry.Manifold.Instances.Sphere
public import TauCeti.Geometry.Manifold.SmoothEmbedding.Concordance
public import TauCeti.KnotTheory.SmoothCircle

import PaperLib.KnotTheory.Slice.AmbientIsotopy
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.MetricSpace.Thickening
import TauCeti.Analysis.Calculus.InverseFunctionTheorem
import TauCeti.Analysis.ODE.GlobalSolution
import TauCeti.Geometry.Manifold.Immersion.Differential

/-!
# Ambient Tangential Concordance Flows

This module constructs global ambient tangential flows on `S³ × ℝ` (where
`S³ := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1`) associated to a smooth collared concordance
`F : TauCeti.SmoothEmbedding.Concordance K₀ K₁` between knots in `S³`, and deduces homotopy
retraction theorems for superlevel complements of `F`.

## Main declarations

* `KnotTheory.Slice.superlevelCompl`, `superlevelCompl_def`, `mem_superlevelCompl_iff`,
  `superlevelCompl_anti`, `isClosed_range_concordance`, `isOpen_superlevelCompl`:
  open superlevel complements `(S³ × (a, ∞)) \ range F` of a smooth concordance.
* `KnotTheory.Slice.exists_tangentialFlow_avoidingBalls`:
  existence of a continuous global ambient flow `Φ : ℝ → S³ × ℝ → S³ × ℝ` preserving
  `(Set.range F)ᶜ`, monotone in height, uniformly Lipschitz in time along the `S³` factor, and
  advancing height at unit speed outside `2`-dilated balls around critical points in `[a, b]`.
* `KnotTheory.Slice.exists_homotopy_retract_superlevelCompl_of_no_crit`:
  homotopy retraction of `superlevelCompl F a` into `superlevelCompl F b` across a regular slab
  `[a, b]`.
* `KnotTheory.Slice.exists_homotopy_retract_across_criticalLevel`:
  homotopy retraction of `superlevelCompl F t₂` into `superlevelCompl F t₀ ∪ ⋃ i, (V i \ range F)`
  across an isolated critical level `c` with finitely many critical points.

## Axioms

All results in this module are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

noncomputable section

open Filter Function Metric Module Set Topology
open scoped ContDiff ContinuousMap EuclideanSpace InnerProductSpace Manifold

namespace KnotTheory.Slice

open TauCeti TauCeti.SmoothEmbedding

attribute [local instance] finrank_euclideanSpace_fin_succ_fact

/-! ### 1. Superlevel Complements of Smooth Concordances -/

section SuperlevelCompl

variable {K₀ K₁ : SmoothCircleEmbedding (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}

/-- The superlevel complement `{(x, t) ∈ S³ × ℝ | (x, t) ∉ range F ∧ a < t}` of a smooth
concordance `F : Concordance K₀ K₁` above height `a`. -/
def superlevelCompl (F : Concordance K₀ K₁) (a : ℝ) :
    Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × ℝ) :=
  {q | q ∉ Set.range F ∧ a < q.2}

/-- Definitional unfolding of `superlevelCompl`. -/
theorem superlevelCompl_def (F : Concordance K₀ K₁) (a : ℝ) :
    superlevelCompl F a = {q | q ∉ Set.range F ∧ a < q.2} := by
  rfl

/-- Membership characterization for `superlevelCompl`. -/
@[simp, grind =]
theorem mem_superlevelCompl_iff (F : Concordance K₀ K₁) (a : ℝ)
    (q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × ℝ) :
    q ∈ superlevelCompl F a ↔ q ∉ Set.range F ∧ a < q.2 := by
  rfl

/-- `superlevelCompl F` is antitone in the height threshold `a`. -/
theorem superlevelCompl_anti (F : Concordance K₀ K₁) {a b : ℝ} (hab : a ≤ b) :
    superlevelCompl F b ⊆ superlevelCompl F a :=
  fun _ ⟨hqF, hqb⟩ ↦ ⟨hqF, hab.trans_lt hqb⟩

/-- The image of a smooth concordance `F : Concordance K₀ K₁` is closed in `S³ × ℝ`. -/
theorem isClosed_range_concordance (F : Concordance K₀ K₁) :
    IsClosed (Set.range F) := by
  have hprop : IsProperMap F := by
    refine isProperMap_iff_isCompact_preimage.2 ⟨F.toSmoothEmbedding.isEmbedding.continuous,
      fun K hK ↦ ?_⟩
    have hpre : IsCompact (F.height ⁻¹' (Prod.snd '' K)) :=
      F.isProperMap_height.isCompact_preimage (hK.image continuous_snd)
    exact hpre.of_isClosed_subset
      (hK.isClosed.preimage F.toSmoothEmbedding.isEmbedding.continuous)
      fun p hp ↦ ⟨F p, hp, (F.height_def p).symm⟩
  exact hprop.isClosed_range

/-- For every `a : ℝ`, `superlevelCompl F a` is an open subset of `S³ × ℝ`. -/
theorem isOpen_superlevelCompl (F : Concordance K₀ K₁) (a : ℝ) :
    IsOpen (superlevelCompl F a) :=
  (isClosed_range_concordance F).isOpen_compl.inter (isOpen_lt continuous_const continuous_snd)

end SuperlevelCompl

/-! ### 2. Smooth Cutoff and Product Bump Helpers -/

section Cutoffs

local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "S3" => sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

private theorem contDiff_finset_prod {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} (s : Finset ι) (f : ι → E → ℝ) (hf : ∀ i ∈ s, ContDiff ℝ ∞ (f i)) :
    ContDiff ℝ ∞ (fun x ↦ ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (contDiff_const : ContDiff ℝ ∞ fun _ : E ↦ (1 : ℝ))
  | @insert a t ha ih =>
    simpa [Finset.prod_insert ha] using
      (hf a (Finset.mem_insert_self a t)).mul (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private def prodBump (c : E4 × ℝ) {rIn rOut : ℝ} (hrIn : 0 < rIn) (hr : rIn < rOut) :
    E4 × ℝ → ℝ := fun y ↦
  (⟨rIn, rOut, hrIn, hr⟩ : ContDiffBump c.1) y.1 * (⟨rIn, rOut, hrIn, hr⟩ : ContDiffBump c.2) y.2

private theorem contDiff_prodBump (c : E4 × ℝ) {rIn rOut : ℝ} (hrIn : 0 < rIn) (hr : rIn < rOut) :
    ContDiff ℝ ∞ (prodBump c hrIn hr) :=
  (((⟨rIn, rOut, hrIn, hr⟩ : ContDiffBump c.1).contDiff (n := ⊤)).comp contDiff_fst).mul
    (((⟨rIn, rOut, hrIn, hr⟩ : ContDiffBump c.2).contDiff (n := ⊤)).comp contDiff_snd)

private theorem prodBump_nonneg (c : E4 × ℝ) {rIn rOut : ℝ} (hrIn : 0 < rIn) (hr : rIn < rOut)
    (y : E4 × ℝ) : 0 ≤ prodBump c hrIn hr y :=
  mul_nonneg (⟨rIn, rOut, hrIn, hr⟩ : ContDiffBump c.1).nonneg
    (⟨rIn, rOut, hrIn, hr⟩ : ContDiffBump c.2).nonneg

private theorem prodBump_eq_one_of_mem_closedBall (c : E4 × ℝ) {rIn rOut : ℝ}
    (hrIn : 0 < rIn) (hr : rIn < rOut) {y : E4 × ℝ} (hy : y ∈ closedBall c rIn) :
    prodBump c hrIn hr y = 1 := by
  rw [mem_closedBall, Prod.dist_eq, max_le_iff] at hy
  simp only [prodBump, (⟨rIn, rOut, hrIn, hr⟩ : ContDiffBump c.1).one_of_mem_closedBall hy.1,
    (⟨rIn, rOut, hrIn, hr⟩ : ContDiffBump c.2).one_of_mem_closedBall hy.2, one_mul]

private theorem prodBump_eq_zero_of_notMem_ball (c : E4 × ℝ) {rIn rOut : ℝ}
    (hrIn : 0 < rIn) (hr : rIn < rOut) {y : E4 × ℝ} (hy : y ∉ ball c rOut) :
    prodBump c hrIn hr y = 0 := by
  rw [mem_ball, Prod.dist_eq, max_lt_iff, not_and_or] at hy
  rcases hy with h1 | h2
  · simp [prodBump, (⟨rIn, rOut, hrIn, hr⟩ : ContDiffBump c.1).zero_of_le_dist (not_lt.1 h1)]
  · simp [prodBump, (⟨rIn, rOut, hrIn, hr⟩ : ContDiffBump c.2).zero_of_le_dist (not_lt.1 h2)]

private theorem tsupport_prodBump_subset_closedBall (c : E4 × ℝ) {rIn rOut : ℝ}
    (hrIn : 0 < rIn) (hr : rIn < rOut) : tsupport (prodBump c hrIn hr) ⊆ closedBall c rOut :=
  closure_minimal (fun _ hy ↦ by
    by_contra h; exact hy (prodBump_eq_zero_of_notMem_ball c hrIn hr fun b ↦
      h (ball_subset_closedBall b))) isClosed_closedBall

private def radBump : ContDiffBump (0 : E4) := ⟨2, 3, by norm_num, by norm_num⟩

private def ballBump (c : S3) {r : ℝ} (hr : 0 < r) : ContDiffBump c.1 :=
  ⟨3 * r / 2, 2 * r, by linarith, by linarith⟩

private def spatialCutoff {r : ℕ} (centers : Fin r → S3) (rad : Fin r → ℝ)
    (hrad : ∀ i, 0 < rad i) (x : E4) : ℝ :=
  radBump x * ∏ i : Fin r, (1 - ballBump (centers i) (hrad i) x)

private theorem contDiff_spatialCutoff {r : ℕ} (centers : Fin r → S3) (rad : Fin r → ℝ)
    (hrad : ∀ i, 0 < rad i) : ContDiff ℝ ∞ (spatialCutoff centers rad hrad) :=
  (radBump.contDiff (n := ⊤)).mul (contDiff_finset_prod Finset.univ _ fun i _ ↦
    contDiff_const.sub ((ballBump (centers i) (hrad i)).contDiff (n := ⊤)))

private theorem spatialCutoff_mem_Icc {r : ℕ} (centers : Fin r → S3) (rad : Fin r → ℝ)
    (hrad : ∀ i, 0 < rad i) (x : E4) : spatialCutoff centers rad hrad x ∈ Icc (0 : ℝ) 1 := by
  have hp0 : 0 ≤ ∏ i : Fin r, (1 - ballBump (centers i) (hrad i) x) :=
    Finset.prod_nonneg fun i _ ↦ by linarith [(ballBump (centers i) (hrad i)).le_one (x := x)]
  have hp1 : ∏ i : Fin r, (1 - ballBump (centers i) (hrad i) x) ≤ 1 :=
    Finset.prod_le_one₀
      (fun i _ ↦ by linarith [(ballBump (centers i) (hrad i)).le_one (x := x)])
      (fun i _ ↦ by linarith [(ballBump (centers i) (hrad i)).nonneg (x := x)])
  exact ⟨mul_nonneg radBump.nonneg hp0,
    by unfold spatialCutoff; nlinarith [radBump.nonneg (x := x), radBump.le_one (x := x)]⟩

private theorem spatialCutoff_eq_zero_of_dist_le {r : ℕ} (centers : Fin r → S3) (rad : Fin r → ℝ)
    (hrad : ∀ i, 0 < rad i) {x : E4} {i : Fin r}
    (hx : dist x (centers i).1 ≤ 3 * rad i / 2) : spatialCutoff centers rad hrad x = 0 := by
  have hp : ∏ j : Fin r, (1 - ballBump (centers j) (hrad j) x) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ i)
      (by linarith [(ballBump (centers i) (hrad i)).one_of_mem_closedBall hx])
  simp [spatialCutoff, hp]

private theorem spatialCutoff_eq_zero_of_three_le_norm {r : ℕ} (centers : Fin r → S3)
    (rad : Fin r → ℝ) (hrad : ∀ i, 0 < rad i) {x : E4} (hx : 3 ≤ ‖x‖) :
    spatialCutoff centers rad hrad x = 0 := by
  have hχ : radBump x = 0 :=
    radBump.zero_of_le_dist (by simpa [radBump, dist_zero_right] using hx)
  simp [spatialCutoff, hχ]

private theorem spatialCutoff_eq_one_of_norm_le_two_and_forall_le_dist {r : ℕ}
    (centers : Fin r → S3) (rad : Fin r → ℝ) (hrad : ∀ i, 0 < rad i) {x : E4} (hn : ‖x‖ ≤ 2)
    (hx : ∀ i, 2 * rad i ≤ dist x (centers i).1) : spatialCutoff centers rad hrad x = 1 := by
  have hχ : radBump x = 1 :=
    radBump.one_of_mem_closedBall (by simpa [radBump, mem_closedBall, dist_zero_right] using hn)
  have hp : ∏ i : Fin r, (1 - ballBump (centers i) (hrad i) x) = 1 :=
    Finset.prod_eq_one fun i _ ↦ by
      linarith [(ballBump (centers i) (hrad i)).zero_of_le_dist (hx i)]
  simp [spatialCutoff, hχ, hp]

private def timeCutoff (a b δ t : ℝ) : ℝ :=
  Real.smoothTransition ((t - (a - δ / 2)) / (δ / 2)) *
    Real.smoothTransition (((b + δ / 2) - t) / (δ / 2))

private theorem contDiff_timeCutoff (a b δ : ℝ) : ContDiff ℝ ∞ (timeCutoff a b δ) :=
  ((Real.smoothTransition.contDiff (n := ⊤)).comp
    ((contDiff_id.sub contDiff_const).div_const _)).mul
    ((Real.smoothTransition.contDiff (n := ⊤)).comp
      ((contDiff_const.sub contDiff_id).div_const _))

private theorem timeCutoff_mem_Icc (a b δ t : ℝ) : timeCutoff a b δ t ∈ Icc (0 : ℝ) 1 :=
  ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _), by
    unfold timeCutoff
    nlinarith [Real.smoothTransition.le_one ((t - (a - δ / 2)) / (δ / 2)),
      Real.smoothTransition.le_one (((b + δ / 2) - t) / (δ / 2)),
      Real.smoothTransition.nonneg (((b + δ / 2) - t) / (δ / 2))]⟩

private theorem timeCutoff_eq_one_of_mem_Icc {a b δ t : ℝ} (hδ : 0 < δ) (ht : t ∈ Icc a b) :
    timeCutoff a b δ t = 1 := by
  unfold timeCutoff
  have h1 : 1 ≤ (t - (a - δ / 2)) / (δ / 2) := by rw [le_div_iff₀ (half_pos hδ)]; linarith [ht.1]
  have h2 : 1 ≤ ((b + δ / 2) - t) / (δ / 2) := by rw [le_div_iff₀ (half_pos hδ)]; linarith [ht.2]
  rw [Real.smoothTransition.one_of_one_le h1, Real.smoothTransition.one_of_one_le h2, one_mul]

private theorem timeCutoff_eq_zero_of_le {a b δ t : ℝ} (hδ : 0 < δ) (ht : t ≤ a - δ / 2) :
    timeCutoff a b δ t = 0 := by
  unfold timeCutoff
  rw [Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)), zero_mul]

private theorem timeCutoff_eq_zero_of_ge {a b δ t : ℝ} (hδ : 0 < δ) (ht : b + δ / 2 ≤ t) :
    timeCutoff a b δ t = 0 := by
  unfold timeCutoff
  have h2 : Real.smoothTransition (((b + δ / 2) - t) / (δ / 2)) = 0 :=
    Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
  rw [h2, mul_zero]

end Cutoffs

/-! ### 3. Lifted Concordance, Regular Vector Field, and Smooth Extension -/

section LiftedConcordance

local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "S3" => sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

variable {K₀ K₁ : SmoothCircleEmbedding (𝓡 3) S3}

private def circleProdLift (u : ℝ × ℝ) : Circle × ℝ := (Circle.exp u.1, u.2)

private def sphereProdCoe (q : S3 × ℝ) : E4 × ℝ := ((q.1 : E4), q.2)

private def Ftilde₁ (F : Concordance K₀ K₁) (u : ℝ × ℝ) : E4 := (F (circleProdLift u)).1.1

private def htilde (F : Concordance K₀ K₁) (u : ℝ × ℝ) : ℝ := F.height (circleProdLift u)

private def FtildeE (F : Concordance K₀ K₁) (u : ℝ × ℝ) : E4 × ℝ := (Ftilde₁ F u, htilde F u)

private theorem FtildeE_eq (F : Concordance K₀ K₁) (u : ℝ × ℝ) :
    FtildeE F u = sphereProdCoe (F (circleProdLift u)) :=
  Prod.ext rfl (F.height_def _)

private theorem contMDiff_circleProdLift :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod 𝓘(ℝ)) ∞ circleProdLift :=
  ((contMDiff_circleExp (m := ∞)).comp (contDiff_fst (n := ∞)).contMDiff).prodMk
    (contDiff_snd (n := ∞)).contMDiff

private theorem contDiff_Ftilde₁ (F : Concordance K₀ K₁) : ContDiff ℝ ∞ (Ftilde₁ F) :=
  ((contMDiff_coe_sphere (m := ∞)).comp
    (contMDiff_fst.comp (F.toSmoothEmbedding.contMDiff.comp contMDiff_circleProdLift))).contDiff

private theorem contDiff_htilde (F : Concordance K₀ K₁) : ContDiff ℝ ∞ (htilde F) :=
  (F.contMDiff_height.comp contMDiff_circleProdLift).contDiff

private theorem contDiff_FtildeE (F : Concordance K₀ K₁) : ContDiff ℝ ∞ (FtildeE F) :=
  (contDiff_Ftilde₁ F).prodMk (contDiff_htilde F)

private theorem norm_Ftilde₁ (F : Concordance K₀ K₁) (u : ℝ × ℝ) : ‖Ftilde₁ F u‖ = 1 :=
  mem_sphere_zero_iff_norm.1 (F (circleProdLift u)).1.2

private theorem FtildeE_shift (F : Concordance K₀ K₁) (u : ℝ × ℝ) (m : ℤ) :
    FtildeE F (u.1 + m * (2 * Real.pi), u.2) = FtildeE F u := by
  have hexp : Circle.exp (u.1 + m * (2 * Real.pi)) = Circle.exp u.1 :=
    Circle.exp_eq_exp.2 ⟨m, rfl⟩
  simp [FtildeE, Ftilde₁, htilde, circleProdLift, hexp]

private theorem fderiv_shift_eq {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {g : ℝ × ℝ → G} (hg : Differentiable ℝ g) (m : ℤ)
    (hper : ∀ u, g (u.1 + m * (2 * Real.pi), u.2) = g u) (u : ℝ × ℝ) :
    fderiv ℝ g (u.1 + m * (2 * Real.pi), u.2) = fderiv ℝ g u := by
  let T : ℝ × ℝ → ℝ × ℝ := fun v ↦ (v.1 + m * (2 * Real.pi), v.2)
  have hT : HasFDerivAt T (ContinuousLinearMap.id ℝ (ℝ × ℝ)) u := by
    have hid : (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ) =
        ContinuousLinearMap.id ℝ (ℝ × ℝ) :=
      ContinuousLinearMap.ext fun _ ↦ rfl
    rw [← hid]
    exact (hasFDerivAt_fst.add_const _).prodMk hasFDerivAt_snd
  have hcomp : HasFDerivAt (g ∘ T) (fderiv ℝ g (T u)) u := by
    simpa using (hg (T u)).hasFDerivAt.comp u hT
  rw [show g ∘ T = g from funext hper] at hcomp
  exact hcomp.fderiv.symm

private theorem mfderiv_circleProdLift_bijective (u : ℝ × ℝ) :
    Function.Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod 𝓘(ℝ)) circleProdLift u) := by
  have hfst : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) Prod.fst u
      (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) Prod.fst u) :=
    ((contDiff_fst (n := ∞)).contMDiff.mdifferentiable (by simp) u).hasMFDerivAt
  have hsnd : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) Prod.snd u
      (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) Prod.snd u) :=
    ((contDiff_snd (n := ∞)).contMDiff.mdifferentiable (by simp) u).hasMFDerivAt
  have hexp : HasMFDerivAt 𝓘(ℝ) (𝓡 1) Circle.exp u.1 (mfderiv 𝓘(ℝ) (𝓡 1) Circle.exp u.1) :=
    ((contMDiff_circleExp (m := ∞)).mdifferentiable (by simp) u.1).hasMFDerivAt
  have hprod := (hexp.comp u hfst).prodMk hsnd
  have hmf : mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod 𝓘(ℝ)) circleProdLift u =
      ((mfderiv 𝓘(ℝ) (𝓡 1) Circle.exp u.1).comp (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) Prod.fst u)).prod
        (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) Prod.snd u) := hprod.mfderiv
  have hfst_eq : ∀ w : TangentSpace 𝓘(ℝ, ℝ × ℝ) u,
      mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) Prod.fst u w =
        (NormedSpace.fromTangentSpace u.1).symm (NormedSpace.fromTangentSpace u w).1 := fun w ↦ by
    rw [mfderiv_eq_fderiv, hasFDerivAt_fst.fderiv]
    rfl
  have hsnd_eq : ∀ w : TangentSpace 𝓘(ℝ, ℝ × ℝ) u,
      mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) Prod.snd u w =
        (NormedSpace.fromTangentSpace u.2).symm (NormedSpace.fromTangentSpace u w).2 := fun w ↦ by
    rw [mfderiv_eq_fderiv, hasFDerivAt_snd.fderiv]
    rfl
  rw [hmf]
  constructor
  · intro w₁ w₂ h
    have h1 : (mfderiv 𝓘(ℝ) (𝓡 1) Circle.exp u.1)
        ((NormedSpace.fromTangentSpace u.1).symm (NormedSpace.fromTangentSpace u w₁).1) =
        (mfderiv 𝓘(ℝ) (𝓡 1) Circle.exp u.1)
        ((NormedSpace.fromTangentSpace u.1).symm (NormedSpace.fromTangentSpace u w₂).1) := by
      have h' : (mfderiv 𝓘(ℝ) (𝓡 1) Circle.exp u.1) (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) Prod.fst u w₁) =
          (mfderiv 𝓘(ℝ) (𝓡 1) Circle.exp u.1) (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) Prod.fst u w₂) :=
        congrArg Prod.fst h
      rwa [hfst_eq, hfst_eq] at h'
    have h2 : (NormedSpace.fromTangentSpace (𝕜 := ℝ) u.2).symm
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) u w₁).2 =
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) u.2).symm
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) u w₂).2 := by
      have h' : mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) Prod.snd u w₁ =
          mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) Prod.snd u w₂ := congrArg Prod.snd h
      rwa [hsnd_eq, hsnd_eq] at h'
    have hx := (NormedSpace.fromTangentSpace (𝕜 := ℝ) u.1).symm.injective
      (injective_mfderiv_circleExp u.1 h1)
    have hy := (NormedSpace.fromTangentSpace (𝕜 := ℝ) u.2).symm.injective h2
    exact (NormedSpace.fromTangentSpace (𝕜 := ℝ) u).injective (Prod.ext hx hy)
  · intro ⟨v₁, v₂⟩
    obtain ⟨x, hx⟩ := surjective_mfderiv_circleExp u.1 v₁
    refine ⟨(NormedSpace.fromTangentSpace (𝕜 := ℝ) u).symm
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) u.1 x,
        NormedSpace.fromTangentSpace (𝕜 := ℝ) u.2 v₂), ?_⟩
    apply Prod.ext
    · change (mfderiv 𝓘(ℝ) (𝓡 1) Circle.exp u.1) (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) Prod.fst u _) = v₁
      rw [hfst_eq, ContinuousLinearEquiv.apply_symm_apply]
      dsimp only
      rw [ContinuousLinearEquiv.symm_apply_apply, hx]
    · change mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) Prod.snd u _ = v₂
      rw [hsnd_eq, ContinuousLinearEquiv.apply_symm_apply]
      exact (NormedSpace.fromTangentSpace (𝕜 := ℝ) u.2).symm_apply_apply v₂

private theorem mem_criticalPoints_iff_fderiv_htilde_eq_zero
    (F : Concordance K₀ K₁) (u : ℝ × ℝ) :
    circleProdLift u ∈ criticalPoints ((𝓡 1).prod 𝓘(ℝ)) F.height ↔
      fderiv ℝ (htilde F) u = 0 := by
  rw [mem_criticalPoints_iff_mfderiv_eq_zero]
  have h1 : MDifferentiableAt ((𝓡 1).prod 𝓘(ℝ)) 𝓘(ℝ) F.height (circleProdLift u) :=
    F.contMDiff_height.mdifferentiable (by simp) _
  have h2 : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod 𝓘(ℝ)) circleProdLift u :=
    contMDiff_circleProdLift.mdifferentiable (by simp) _
  have hcomp : mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) (htilde F) u =
      (mfderiv ((𝓡 1).prod 𝓘(ℝ)) 𝓘(ℝ) F.height (circleProdLift u)).comp
        (mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod 𝓘(ℝ)) circleProdLift u) :=
    mfderiv_comp u h1 h2
  have hmf : mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) (htilde F) u = 0 ↔ fderiv ℝ (htilde F) u = 0 := by
    rw [mfderiv_eq_fderiv]
    constructor
    · intro h
      refine ContinuousLinearMap.ext fun v ↦ ?_
      have hv := congrArg (fun L ↦ L ((NormedSpace.fromTangentSpace u).symm v)) h
      simp only [ContinuousLinearMap.comp_apply, zero_apply] at hv
      have hv' : (NormedSpace.fromTangentSpace (𝕜 := ℝ) (htilde F u)).symm
          (fderiv ℝ (htilde F) u v) = 0 := by simpa using hv
      exact (NormedSpace.fromTangentSpace (𝕜 := ℝ) (htilde F u)).symm.injective
        (by simp only [zero_apply, map_zero]; exact hv')
    · intro h; rw [h, ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero]
  rw [← hmf, hcomp]
  constructor
  · intro h; exact ContinuousLinearMap.ext fun w ↦ by rw [ContinuousLinearMap.comp_apply, h]; rfl
  · intro h
    refine ContinuousLinearMap.ext fun v ↦ ?_
    obtain ⟨w, hw⟩ := (mfderiv_circleProdLift_bijective u).2 v
    have hv := congrArg (fun L ↦ L w) h
    change (mfderiv ((𝓡 1).prod 𝓘(ℝ)) 𝓘(ℝ) F.height (circleProdLift u))
      (mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod 𝓘(ℝ)) circleProdLift u w) = 0 at hv
    rw [hw] at hv
    exact hv

private theorem injective_mfderiv_coe_sphere (x : S3) :
    Function.Injective (mfderiv (𝓡 3) 𝓘(ℝ, E4) ((↑) : S3 → E4) x) :=
  Function.Injective.of_comp (f := NormedSpace.fromTangentSpace (x : E4))
    (injective_mvfderiv_subtypeVal_sphere x)

private theorem injective_fderiv_FtildeE (F : Concordance K₀ K₁) (u : ℝ × ℝ) :
    Function.Injective (fderiv ℝ (FtildeE F) u) := by
  have h1 : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod 𝓘(ℝ)) circleProdLift u :=
    contMDiff_circleProdLift.mdifferentiable (by simp) _
  have h2 : MDifferentiableAt ((𝓡 1).prod 𝓘(ℝ)) ((𝓡 3).prod 𝓘(ℝ)) F (circleProdLift u) :=
    F.toSmoothEmbedding.contMDiff.mdifferentiable (by simp) _
  have hF1 : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) ((𝓡 3).prod 𝓘(ℝ)) (F ∘ circleProdLift) u :=
    h2.comp u h1
  have hcoe : MDifferentiableAt (𝓡 3) 𝓘(ℝ, E4) ((↑) : S3 → E4) (F (circleProdLift u)).1 :=
    (contMDiff_coe_sphere (m := ∞)).mdifferentiable (by simp) _
  have hfst : MDifferentiableAt ((𝓡 3).prod 𝓘(ℝ)) (𝓡 3) Prod.fst (F (circleProdLift u)) :=
    mdifferentiableAt_fst
  have hsnd : MDifferentiableAt ((𝓡 3).prod 𝓘(ℝ)) 𝓘(ℝ) Prod.snd (F (circleProdLift u)) :=
    mdifferentiableAt_snd
  have hinj2 : Function.Injective
      (mfderiv ((𝓡 1).prod 𝓘(ℝ)) ((𝓡 3).prod 𝓘(ℝ)) F (circleProdLift u)) :=
    ((F.toSmoothEmbedding.contMDiff.contMDiffOn).isImmersionAt_iff_injective_mfderiv
      isOpen_univ (mem_univ _) (by simp)).1
      (isImmersion_iff_forall_isImmersionAt.1 F.toSmoothEmbedding.isImmersion (circleProdLift u))
  have hker : ∀ v : ℝ × ℝ, fderiv ℝ (FtildeE F) u v = 0 → v = 0 := by
    intro v hv
    have hfd_prod : fderiv ℝ (FtildeE F) u =
        (fderiv ℝ (Ftilde₁ F) u).prod (fderiv ℝ (htilde F) u) :=
      (((contDiff_Ftilde₁ F).differentiable (by simp) u).hasFDerivAt.prodMk
        ((contDiff_htilde F).differentiable (by simp) u).hasFDerivAt).fderiv
    rw [hfd_prod, ContinuousLinearMap.prod_apply] at hv
    have hv1 : fderiv ℝ (Ftilde₁ F) u v = 0 := congrArg Prod.fst hv
    have hv2 : fderiv ℝ (htilde F) u v = 0 := congrArg Prod.snd hv
    let w := mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod 𝓘(ℝ)) circleProdLift u
      ((NormedSpace.fromTangentSpace u).symm v)
    let z := mfderiv ((𝓡 1).prod 𝓘(ℝ)) ((𝓡 3).prod 𝓘(ℝ)) F (circleProdLift u) w
    have hz1 : z.1 = 0 := by
      have hm1 : mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E4) (Ftilde₁ F) u
          ((NormedSpace.fromTangentSpace u).symm v) = 0 := by
        rw [mfderiv_eq_fderiv]; simp [hv1]
      have hcomp1 : mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E4) (Ftilde₁ F) u =
          (mfderiv (𝓡 3) 𝓘(ℝ, E4) ((↑) : S3 → E4) (F (circleProdLift u)).1).comp
            ((mfderiv ((𝓡 3).prod 𝓘(ℝ)) (𝓡 3) Prod.fst (F (circleProdLift u))).comp
              ((mfderiv ((𝓡 1).prod 𝓘(ℝ)) ((𝓡 3).prod 𝓘(ℝ)) F (circleProdLift u)).comp
                (mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod 𝓘(ℝ)) circleProdLift u))) := by
        change mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E4)
          (((↑) : S3 → E4) ∘ (Prod.fst ∘ (F ∘ circleProdLift))) u = _
        rw [mfderiv_comp u hcoe (hfst.comp u hF1), mfderiv_comp u hfst hF1, mfderiv_comp u h2 h1]
        rfl
      rw [hcomp1] at hm1
      have hfst_apply :
          mfderiv ((𝓡 3).prod 𝓘(ℝ)) (𝓡 3) Prod.fst (F (circleProdLift u)) z = z.1 := by
        rw [mfderiv_fst]; rfl
      have hm1' : mfderiv (𝓡 3) 𝓘(ℝ, E4) ((↑) : S3 → E4) (F (circleProdLift u)).1 z.1 = 0 := by
        rw [← hfst_apply]
        exact hm1
      exact injective_mfderiv_coe_sphere (F (circleProdLift u)).1
        (hm1'.trans (map_zero _).symm)
    have hz2 : z.2 = 0 := by
      have hm2 : mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) (htilde F) u
          ((NormedSpace.fromTangentSpace u).symm v) = 0 := by
        rw [mfderiv_eq_fderiv]; simp [hv2]
      have hcomp2 : mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) (htilde F) u =
          (mfderiv ((𝓡 3).prod 𝓘(ℝ)) 𝓘(ℝ) Prod.snd (F (circleProdLift u))).comp
            ((mfderiv ((𝓡 1).prod 𝓘(ℝ)) ((𝓡 3).prod 𝓘(ℝ)) F (circleProdLift u)).comp
              (mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod 𝓘(ℝ)) circleProdLift u)) := by
        have : htilde F = Prod.snd ∘ (F ∘ circleProdLift) := funext fun p ↦ F.height_def _
        rw [this, mfderiv_comp u hsnd hF1, mfderiv_comp u h2 h1]
        rfl
      rw [hcomp2] at hm2
      have hsnd_apply :
          mfderiv ((𝓡 3).prod 𝓘(ℝ)) 𝓘(ℝ) Prod.snd (F (circleProdLift u)) z = z.2 := by
        rw [mfderiv_snd]; rfl
      rw [← hsnd_apply]
      exact hm2
    have hz0 : z = 0 := Prod.ext hz1 hz2
    have hw0 : w = 0 := hinj2 (by simpa [z] using hz0)
    have htv0 : (NormedSpace.fromTangentSpace (𝕜 := ℝ) u).symm v = 0 :=
      (mfderiv_circleProdLift_bijective u).1 (by simpa [w] using hw0)
    exact (NormedSpace.fromTangentSpace (𝕜 := ℝ) u).symm.injective (htv0.trans (map_zero _).symm)
  intro v₁ v₂ h
  have hsub : fderiv ℝ (FtildeE F) u (v₁ - v₂) = 0 := by rw [map_sub, h, sub_self]
  exact sub_eq_zero.1 (hker _ hsub)

private def Utilde (F : Concordance K₀ K₁) : Set (ℝ × ℝ) := {u | fderiv ℝ (htilde F) u ≠ 0}

private theorem isOpen_Utilde (F : Concordance K₀ K₁) : IsOpen (Utilde F) :=
  isOpen_ne.preimage ((contDiff_htilde F).continuous_fderiv (by simp))

private def gradH1 (F : Concordance K₀ K₁) (u : ℝ × ℝ) : ℝ := fderiv ℝ (htilde F) u (1, 0)

private def gradH2 (F : Concordance K₀ K₁) (u : ℝ × ℝ) : ℝ := fderiv ℝ (htilde F) u (0, 1)

private def gradHNormSq (F : Concordance K₀ K₁) (u : ℝ × ℝ) : ℝ :=
  gradH1 F u ^ 2 + gradH2 F u ^ 2

private theorem gradHNormSq_pos {F : Concordance K₀ K₁} {u : ℝ × ℝ} (hu : u ∈ Utilde F) :
    0 < gradHNormSq F u := by
  have hne : gradH1 F u ≠ 0 ∨ gradH2 F u ≠ 0 := by
    by_contra h
    push Not at h
    apply hu
    refine ContinuousLinearMap.ext fun ⟨x, y⟩ ↦ ?_
    have hdec : (x, y) = x • ((1 : ℝ), (0 : ℝ)) + y • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
    rw [hdec, map_add, map_smul, map_smul]
    simp [gradH1, gradH2] at h
    simp [h.1, h.2]
  rcases hne with h1 | h2
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h1) (sq_nonneg _)
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h2)

private def vtilde (F : Concordance K₀ K₁) (u : ℝ × ℝ) : ℝ × ℝ :=
  (gradH1 F u / gradHNormSq F u, gradH2 F u / gradHNormSq F u)

private def wSigma (F : Concordance K₀ K₁) (u : ℝ × ℝ) : E4 :=
  fderiv ℝ (Ftilde₁ F) u (vtilde F u)

private theorem fderiv_htilde_vtilde {F : Concordance K₀ K₁} {u : ℝ × ℝ} (hu : u ∈ Utilde F) :
    fderiv ℝ (htilde F) u (vtilde F u) = 1 := by
  have hdec : vtilde F u =
      (gradH1 F u / gradHNormSq F u) • ((1 : ℝ), (0 : ℝ)) +
        (gradH2 F u / gradHNormSq F u) • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp [vtilde]
  rw [hdec, map_add, map_smul, map_smul]
  change (gradH1 F u / gradHNormSq F u) * gradH1 F u +
    (gradH2 F u / gradHNormSq F u) * gradH2 F u = 1
  have hpos : gradHNormSq F u ≠ 0 := (gradHNormSq_pos hu).ne'
  field_simp [hpos]
  unfold gradHNormSq
  ring

private theorem inner_wSigma_Ftilde₁_eq_zero (F : Concordance K₀ K₁) (u : ℝ × ℝ) :
    ⟪wSigma F u, Ftilde₁ F u⟫_ℝ = 0 := by
  let γ : ℝ → E4 := fun t ↦ Ftilde₁ F (u + t • vtilde F u)
  have hγ_const : (fun t ↦ ⟪γ t, γ t⟫_ℝ) = fun _ ↦ (1 : ℝ) := funext fun t ↦ by
    rw [real_inner_self_eq_norm_sq, norm_Ftilde₁, one_pow]
  have hlin : HasDerivAt (fun t : ℝ ↦ u + t • vtilde F u) (vtilde F u) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (vtilde F u)).const_add u
  have hγ : HasDerivAt γ (wSigma F u) 0 := by
    have hf : HasFDerivAt (Ftilde₁ F) (fderiv ℝ (Ftilde₁ F) u) (u + (0 : ℝ) • vtilde F u) := by
      simpa using ((contDiff_Ftilde₁ F).differentiable (by simp) u).hasFDerivAt
    exact hf.comp_hasDerivAt 0 hlin
  have hinner := hγ.inner ℝ hγ
  have hzero : HasDerivAt (fun t : ℝ ↦ ⟪γ t, γ t⟫_ℝ) 0 0 := by
    rw [hγ_const]; exact hasDerivAt_const (0 : ℝ) (1 : ℝ)
  have heq := hinner.unique hzero
  have h0 : γ 0 = Ftilde₁ F u := by simp [γ]
  rw [h0, real_inner_comm (Ftilde₁ F u) (wSigma F u)] at heq
  linarith [real_inner_comm (Ftilde₁ F u) (wSigma F u)]

private theorem contDiffOn_vtilde (F : Concordance K₀ K₁) :
    ContDiffOn ℝ ∞ (vtilde F) (Utilde F) := by
  have hfd : ContDiff ℝ ∞ (fderiv ℝ (htilde F)) := (contDiff_htilde F).fderiv_right (by simp)
  have h1 : ContDiff ℝ ∞ (gradH1 F) := hfd.clm_apply contDiff_const
  have h2 : ContDiff ℝ ∞ (gradH2 F) := hfd.clm_apply contDiff_const
  have hd : ContDiff ℝ ∞ (gradHNormSq F) := (h1.pow 2).add (h2.pow 2)
  exact (h1.contDiffOn.div hd.contDiffOn fun _ hu ↦ (gradHNormSq_pos hu).ne').prodMk
    (h2.contDiffOn.div hd.contDiffOn fun _ hu ↦ (gradHNormSq_pos hu).ne')

private theorem contDiffOn_wSigma (F : Concordance K₀ K₁) :
    ContDiffOn ℝ ∞ (wSigma F) (Utilde F) :=
  ((contDiff_Ftilde₁ F).fderiv_right (by simp)).contDiffOn.clm_apply (contDiffOn_vtilde F)

private theorem vtilde_shift (F : Concordance K₀ K₁) (u : ℝ × ℝ) (m : ℤ) :
    vtilde F (u.1 + m * (2 * Real.pi), u.2) = vtilde F u := by
  have hfd := fderiv_shift_eq ((contDiff_htilde F).differentiable (by simp)) m
    (fun v ↦ congrArg Prod.snd (FtildeE_shift F v m)) u
  simp [vtilde, gradHNormSq, gradH1, gradH2, hfd]

private theorem wSigma_shift (F : Concordance K₀ K₁) (u : ℝ × ℝ) (m : ℤ) :
    wSigma F (u.1 + m * (2 * Real.pi), u.2) = wSigma F u := by
  have hfd := fderiv_shift_eq ((contDiff_Ftilde₁ F).differentiable (by simp)) m
    (fun v ↦ congrArg Prod.fst (FtildeE_shift F v m)) u
  simp [wSigma, hfd, vtilde_shift]

private theorem exists_pad_no_crit (F : Concordance K₀ K₁) {a b : ℝ} (hab : a < b)
    {r : ℕ} (centers : Fin r → S3) (rad : Fin r → ℝ)
    (hreg : ∀ p ∈ criticalPoints ((𝓡 1).prod 𝓘(ℝ)) F.height,
      F.height p ∈ Icc a b → ∃ i, (F p).1 ∈ ball (centers i) (rad i)) :
    ∃ δ_pad : ℝ, 0 < δ_pad ∧
      ∀ p ∈ criticalPoints ((𝓡 1).prod 𝓘(ℝ)) F.height,
        F.height p ∈ Icc (a - δ_pad) (b + δ_pad) →
          ∃ i, (F p).1 ∈ ball (centers i) (rad i) := by
  let C_bad : Set (Circle × ℝ) :=
    criticalPoints ((𝓡 1).prod 𝓘(ℝ)) F.height ∩ {p | ∀ i, (F p).1 ∉ ball (centers i) (rad i)}
  have hC_closed : IsClosed {p : Circle × ℝ | ∀ i, (F p).1 ∉ ball (centers i) (rad i)} := by
    rw [show {p : Circle × ℝ | ∀ i, (F p).1 ∉ ball (centers i) (rad i)} =
      ⋂ i, (fun p ↦ (F p).1) ⁻¹' (ball (centers i) (rad i))ᶜ from by ext; simp]
    exact isClosed_iInter fun i ↦ isOpen_ball.isClosed_compl.preimage
      (continuous_fst.comp F.toSmoothEmbedding.isEmbedding.continuous)
  have himg_closed : IsClosed (F.height '' C_bad) :=
    (((F.isCompact_criticalPoints_height (by simp)).inter_right hC_closed).image
      F.continuous_height).isClosed
  have hsub : Icc a b ⊆ (F.height '' C_bad)ᶜ := by
    rintro t ht ⟨p, ⟨hcrit, hout⟩, rfl⟩
    obtain ⟨i, hi⟩ := hreg p hcrit ht
    exact hout i hi
  obtain ⟨ε, hε, hthick⟩ :=
    isCompact_Icc.exists_thickening_subset_open himg_closed.isOpen_compl hsub
  refine ⟨ε / 2, half_pos hε, fun p hcrit hp ↦ ?_⟩
  by_contra hnone
  push Not at hnone
  have hp_mem : F.height p ∈ thickening ε (Icc a b) := by
    rw [Metric.mem_thickening_iff]
    by_cases h1 : F.height p < a
    · exact ⟨a, left_mem_Icc.2 hab.le, by
        rw [Real.dist_eq, abs_of_neg (by linarith)]; linarith [hp.1]⟩
    · by_cases h2 : b < F.height p
      · exact ⟨b, right_mem_Icc.2 hab.le, by
          rw [Real.dist_eq, abs_of_pos (by linarith)]; linarith [hp.2]⟩
      · exact ⟨F.height p, ⟨not_lt.1 h1, not_lt.1 h2⟩, by simp [hε]⟩
  exact hthick hp_mem ⟨p, ⟨hcrit, hnone⟩, rfl⟩

private theorem exists_local_extension (F : Concordance K₀ K₁) {u₀ : ℝ × ℝ}
    (hu₀ : u₀ ∈ Utilde F) :
    ∃ (O : Set (E4 × ℝ)) (W : E4 × ℝ → E4),
      IsOpen O ∧ FtildeE F u₀ ∈ O ∧ ContDiffOn ℝ ∞ W O ∧
      ∀ u : ℝ × ℝ, FtildeE F u ∈ O → W (FtildeE F u) = wSigma F u := by
  let L : (ℝ × ℝ) →L[ℝ] (E4 × ℝ) := fderiv ℝ (FtildeE F) u₀
  obtain ⟨P₀, hP₀⟩ := LinearMap.exists_leftInverse_of_injective L.toLinearMap
    (LinearMap.ker_eq_bot.2 (injective_fderiv_FtildeE F u₀))
  let P : (E4 × ℝ) →L[ℝ] (ℝ × ℝ) := P₀.toContinuousLinearMap
  have hPL : P.comp L = ContinuousLinearMap.id ℝ (ℝ × ℝ) :=
    ContinuousLinearMap.ext fun v ↦ LinearMap.congr_fun hP₀ v
  let g : ℝ × ℝ → ℝ × ℝ := fun u ↦ P (FtildeE F u)
  have hg_cd : ContDiff ℝ ∞ g := P.contDiff.comp (contDiff_FtildeE F)
  have hg_strict : HasStrictFDerivAt g
      ((ContinuousLinearEquiv.refl ℝ (ℝ × ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))) u₀ := by
    have hf : HasStrictFDerivAt (FtildeE F) L u₀ :=
      (contDiff_FtildeE F).contDiffAt.hasStrictFDerivAt
        (((contDiff_FtildeE F).differentiable (by simp) u₀).hasFDerivAt) (by simp)
    simpa [g, hPL] using P.hasStrictFDerivAt.comp u₀ hf
  let e := hg_strict.toOpenPartialHomeomorph g
  have hu₀_src : u₀ ∈ e.source := hg_strict.mem_toOpenPartialHomeomorph_source
  have hgu₀_tgt : g u₀ ∈ e.target := e.map_source hu₀_src
  have he_symm_cd : ContDiffOn ℝ ∞ e.symm e.target :=
    hg_strict.contDiffOn_toOpenPartialHomeomorph_symm hg_cd.contDiffOn
  have hopen_lift : IsOpenMap circleProdLift :=
    ((isLocalDiffeomorph_circleExp (k := ∞) (by simp)).isOpenMap).prodMap IsOpenMap.id
  obtain ⟨W_S, hW_S_open, hW_S_pre⟩ :=
    F.toSmoothEmbedding.isEmbedding.isInducing.isOpen_iff.1 (hopen_lift e.source e.open_source)
  rw [Concordance.coe_toSmoothEmbedding] at hW_S_pre
  have hind_coe : IsInducing sphereProdCoe :=
    Topology.IsInducing.subtypeVal.prodMap IsInducing.id
  obtain ⟨W_E, hW_E_open, hW_E_pre⟩ := hind_coe.isOpen_iff.1 hW_S_open
  let r_loc : E4 × ℝ → ℝ × ℝ := fun y ↦ e.symm (P y)
  have hr_cd : ContDiffOn ℝ ∞ r_loc (P ⁻¹' e.target) :=
    he_symm_cd.comp P.contDiff.contDiffOn (mapsTo_preimage P e.target)
  let O₂ : Set (E4 × ℝ) := (P ⁻¹' e.target) ∩ r_loc ⁻¹' Utilde F
  have hO₂_open : IsOpen O₂ :=
    hr_cd.continuousOn.isOpen_inter_preimage (e.open_target.preimage P.continuous)
      (isOpen_Utilde F)
  refine ⟨O₂ ∩ W_E, fun y ↦ wSigma F (r_loc y), hO₂_open.inter hW_E_open, ?_, ?_, ?_⟩
  · have hr_u₀ : r_loc (FtildeE F u₀) = u₀ := by
      change e.symm (g u₀) = u₀
      rw [← congrFun hg_strict.toOpenPartialHomeomorph_coe u₀]
      exact e.left_inv hu₀_src
    refine ⟨⟨hgu₀_tgt, by change r_loc (FtildeE F u₀) ∈ Utilde F; rw [hr_u₀]; exact hu₀⟩, ?_⟩
    rw [FtildeE_eq, ← mem_preimage, hW_E_pre, ← mem_preimage, hW_S_pre]
    exact ⟨u₀, hu₀_src, rfl⟩
  · exact (contDiffOn_wSigma F).comp (hr_cd.mono (inter_subset_left.trans inter_subset_left))
      (fun _ hy ↦ hy.1.2)
  · intro u hu
    have huW : sphereProdCoe (F (circleProdLift u)) ∈ W_E := by rw [← FtildeE_eq]; exact hu.2
    rw [← mem_preimage, hW_E_pre, ← mem_preimage, hW_S_pre] at huW
    obtain ⟨v, hv_src, hv_eq⟩ := huW
    have hvF : FtildeE F v = FtildeE F u := by simp only [FtildeE, Ftilde₁, htilde, hv_eq]
    have hrv : r_loc (FtildeE F u) = v := by
      rw [← hvF]
      change e.symm (g v) = v
      rw [← congrFun hg_strict.toOpenPartialHomeomorph_coe v]
      exact e.left_inv hv_src
    dsimp only
    rw [hrv]
    have h1 : Circle.exp u.1 = Circle.exp v.1 :=
      congrArg (Prod.fst : Circle × ℝ → Circle) hv_eq.symm
    have h2 : u.2 = v.2 := congrArg (Prod.snd : Circle × ℝ → ℝ) hv_eq.symm
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h1
    have hu_eq : u = (v.1 + m * (2 * Real.pi), v.2) := Prod.ext hm h2
    rw [hu_eq, wSigma_shift]

private theorem exists_global_tangential_extension (F : Concordance K₀ K₁)
    {a b δ_pad : ℝ} {r : ℕ} (centers : Fin r → S3) (rad : Fin r → ℝ)
    (hno : ∀ p ∈ criticalPoints ((𝓡 1).prod 𝓘(ℝ)) F.height,
      F.height p ∈ Icc (a - δ_pad) (b + δ_pad) → ∃ i, (F p).1 ∈ ball (centers i) (rad i)) :
    ∃ W_vec : E4 × ℝ → E4,
      ContDiff ℝ ∞ W_vec ∧ HasCompactSupport W_vec ∧ (∀ x t, ⟪W_vec (x, t), x⟫_ℝ = 0) ∧
      (∀ u : ℝ × ℝ, htilde F u ∈ Icc (a - δ_pad) (b + δ_pad) →
        (∀ i, (F (circleProdLift u)).1 ∉ ball (centers i) (rad i)) →
        W_vec (FtildeE F u) = wSigma F u) := by
  classical
  let K_reg : Set (Circle × ℝ) :=
    F.height ⁻¹' Icc (a - δ_pad) (b + δ_pad) ∩ {p | ∀ i, (F p).1 ∉ ball (centers i) (rad i)}
  have hK_closed : IsClosed {p : Circle × ℝ | ∀ i, (F p).1 ∉ ball (centers i) (rad i)} := by
    rw [show {p : Circle × ℝ | ∀ i, (F p).1 ∉ ball (centers i) (rad i)} =
      ⋂ i, (fun p ↦ (F p).1) ⁻¹' (ball (centers i) (rad i))ᶜ from by ext; simp]
    exact isClosed_iInter fun i ↦ isOpen_ball.isClosed_compl.preimage
      (continuous_fst.comp F.toSmoothEmbedding.isEmbedding.continuous)
  let K_img : Set (E4 × ℝ) := (sphereProdCoe ∘ F) '' K_reg
  have hK_img_comp : IsCompact K_img :=
    ((F.isProperMap_height.isCompact_preimage isCompact_Icc).inter_right hK_closed).image
      ((continuous_subtype_val.prodMap continuous_id).comp
        F.toSmoothEmbedding.isEmbedding.continuous)
  have hloc : ∀ y ∈ K_img, ∃ (O : Set (E4 × ℝ)) (W : E4 × ℝ → E4) (ρ : ℝ),
      IsOpen O ∧ 0 < ρ ∧ ρ < 1 / 4 ∧ closedBall y ρ ⊆ O ∧ ContDiffOn ℝ ∞ W O ∧
      ∀ u : ℝ × ℝ, FtildeE F u ∈ O → W (FtildeE F u) = wSigma F u := by
    rintro y ⟨p, hp, rfl⟩
    obtain ⟨θ, hθ⟩ := Circle.exp_surjective p.1
    let u₀ : ℝ × ℝ := (θ, p.2)
    have hu₀_lift : circleProdLift u₀ = p := Prod.ext hθ rfl
    have hu₀_reg : u₀ ∈ Utilde F := by
      intro h0
      rw [← mem_criticalPoints_iff_fderiv_htilde_eq_zero, hu₀_lift] at h0
      obtain ⟨i, hi⟩ := hno p h0 hp.1
      exact hp.2 i hi
    obtain ⟨O, W, hO, hyO, hW_cd, hW_eq⟩ := exists_local_extension F hu₀_reg
    rw [FtildeE_eq, hu₀_lift] at hyO
    obtain ⟨ρ₀, hρ₀, hball⟩ := Metric.isOpen_iff.1 hO _ hyO
    refine ⟨O, W, min (ρ₀ / 2) (1 / 8), hO, lt_min (half_pos hρ₀) (by norm_num),
      (min_le_right _ _).trans_lt (by norm_num),
      (closedBall_subset_ball ((min_le_left _ _).trans_lt (half_lt_self hρ₀))).trans hball,
      hW_cd, hW_eq⟩
  choose O_of W_of ρ_of hO_open hρ_pos hρ_lt hcb_sub hW_cd hW_eq using hloc
  obtain ⟨s, hs⟩ := hK_img_comp.elim_finite_subcover
    (fun y : K_img ↦ ball y.1 (ρ_of y.1 y.2 / 2)) (fun _ ↦ isOpen_ball)
    fun y hy ↦ mem_iUnion.2 ⟨⟨y, hy⟩, mem_ball_self (half_pos (hρ_pos y hy))⟩
  let b : K_img → E4 × ℝ → ℝ := fun y ↦
    prodBump y.1 (half_pos (hρ_pos y.1 y.2)) (half_lt_self (hρ_pos y.1 y.2))
  let term : K_img → E4 × ℝ → E4 := fun y z ↦
    if z ∈ O_of y.1 y.2 then b y z • W_of y.1 y.2 z else 0
  have hterm_cd : ∀ y : K_img, ContDiff ℝ ∞ (term y) := fun y ↦ by
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : z ∈ O_of y.1 y.2
    · have hev : term y =ᶠ[𝓝 z] fun w ↦ b y w • W_of y.1 y.2 w := by
        filter_upwards [(hO_open y.1 y.2).mem_nhds hz] with w hw; simp [term, hw]
      exact (((contDiff_prodBump y.1 _ _).contDiffAt).smul
        ((hW_cd y.1 y.2).contDiffAt ((hO_open y.1 y.2).mem_nhds hz))).congr_of_eventuallyEq hev
    · have hts : z ∉ tsupport (b y) := fun hmem ↦
        hz (hcb_sub y.1 y.2 (tsupport_prodBump_subset_closedBall y.1 _ _ hmem))
      have hev : term y =ᶠ[𝓝 z] 0 := by
        filter_upwards [(isClosed_tsupport (b y)).isOpen_compl.mem_nhds hts] with w hw
        have hb0 : b y w = 0 := by by_contra hne; exact hw (subset_closure hne)
        simp [term, hb0]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  let S : E4 × ℝ → ℝ := fun z ↦ ∑ y ∈ s, b y z
  have hS_cd : ContDiff ℝ ∞ S := ContDiff.sum fun y _ ↦ contDiff_prodBump y.1 _ _
  have hS_nonneg : ∀ z, 0 ≤ S z := fun z ↦
    Finset.sum_nonneg fun y _ ↦ prodBump_nonneg y.1 _ _ z
  let W₁ : E4 × ℝ → E4 := fun z ↦
    (Real.smoothTransition (2 * S z - 1) / S z) • ∑ y ∈ s, term y z
  have hW₁_cd : ContDiff ℝ ∞ W₁ := by
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hSz : 0 < S z
    · exact (((Real.smoothTransition.contDiffAt (n := ⊤)).comp z
        ((contDiff_const.mul hS_cd).sub contDiff_const).contDiffAt).div hS_cd.contDiffAt
          hSz.ne').smul (ContDiff.sum fun y _ ↦ hterm_cd y).contDiffAt
    · have hev : W₁ =ᶠ[𝓝 z] 0 := by
        filter_upwards [(isOpen_lt hS_cd.continuous continuous_const).mem_nhds
          (by linarith [hS_nonneg z] : S z < 1 / 2)] with w hw
        simp [W₁, Real.smoothTransition.zero_of_nonpos (by linarith : 2 * S w - 1 ≤ 0)]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  have hW₁_supp : ∀ z, W₁ z ≠ 0 → ∃ y ∈ s, z ∈ closedBall y.1 (ρ_of y.1 y.2) := by
    intro z hz
    by_contra hnone
    push Not at hnone
    have hSz : S z = 0 := Finset.sum_eq_zero fun y hy ↦
      prodBump_eq_zero_of_notMem_ball y.1 _ _ fun hb ↦ hnone y hy (ball_subset_closedBall hb)
    exact hz (by simp [W₁, hSz])
  have hW₁_comp : HasCompactSupport W₁ :=
    HasCompactSupport.of_support_subset_isCompact
      (s.isCompact_biUnion fun y _ ↦ isCompact_closedBall y.1 (ρ_of y.1 y.2)) fun z hz ↦ by
        obtain ⟨y, hy, hzy⟩ := hW₁_supp z hz; exact mem_biUnion hy hzy
  have hW₁_zero_norm : ∀ z : E4 × ℝ, ‖z.1‖ < 3 / 4 → W₁ z = 0 := by
    intro z hz
    by_contra hne
    obtain ⟨y, _, hzy⟩ := hW₁_supp z hne
    obtain ⟨p, _, hp_eq⟩ := y.2
    have hy1 : ‖y.1.1‖ = 1 := by rw [← hp_eq]; exact mem_sphere_zero_iff_norm.1 (F p).1.2
    have hdist : dist z.1 y.1.1 ≤ ρ_of y.1 y.2 :=
      (max_le_iff.1 (by simpa [Prod.dist_eq] using hzy)).1
    have hnorm_diff : ‖y.1.1‖ - ‖z.1‖ ≤ ‖y.1.1 - z.1‖ := norm_sub_norm_le _ _
    have hdist_eq : ‖y.1.1 - z.1‖ = dist z.1 y.1.1 := by rw [dist_comm, dist_eq_norm]
    linarith [hρ_lt y.1 y.2]
  let W_vec : E4 × ℝ → E4 := fun z ↦
    if 1 / 2 < ‖z.1‖ then W₁ z - (⟪W₁ z, z.1⟫_ℝ / ‖z.1‖ ^ 2) • z.1 else 0
  have hW_vec_cd : ContDiff ℝ ∞ W_vec := by
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : 1 / 2 < ‖z.1‖
    · have hev : W_vec =ᶠ[𝓝 z] fun w ↦ W₁ w - (⟪W₁ w, w.1⟫_ℝ / ‖w.1‖ ^ 2) • w.1 := by
        filter_upwards [(isOpen_lt continuous_const (continuous_norm.comp continuous_fst)).mem_nhds
          hz] with w hw
        have hw' : 1 / 2 < ‖w.1‖ := hw
        simp only [W_vec, hw', ite_true]
      have hnsq : ContDiff ℝ ∞ (fun w : E4 × ℝ ↦ ‖w.1‖ ^ 2) := by
        rw [show (fun w : E4 × ℝ ↦ ‖w.1‖ ^ 2) = fun w ↦ ⟪w.1, w.1⟫_ℝ from
          funext fun w ↦ (real_inner_self_eq_norm_sq w.1).symm]
        exact contDiff_fst.inner ℝ contDiff_fst
      exact (hW₁_cd.contDiffAt.sub (((hW₁_cd.inner ℝ contDiff_fst).contDiffAt.div
        hnsq.contDiffAt (pow_ne_zero 2 (by linarith))).smul
          contDiff_fst.contDiffAt)).congr_of_eventuallyEq hev
    · have hev : W_vec =ᶠ[𝓝 z] 0 := by
        filter_upwards [(isOpen_lt (continuous_norm.comp continuous_fst) continuous_const).mem_nhds
          (by linarith : ‖z.1‖ < 3 / 4)] with w hw; simp [W_vec, hW₁_zero_norm w hw]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  have hW_vec_comp : HasCompactSupport W_vec :=
    hW₁_comp.mono fun z hz h0 ↦ hz (by simp [W_vec, h0])
  have hW_vec_orth : ∀ x t, ⟪W_vec (x, t), x⟫_ℝ = 0 := by
    intro x t
    by_cases hx : 1 / 2 < ‖x‖
    · simp only [W_vec, hx, ite_true]
      have horth_proj : ∀ v : E4, ⟪v - (⟪v, x⟫_ℝ / ‖x‖ ^ 2) • x, x⟫_ℝ = 0 := fun v ↦ by
        rw [inner_sub_left, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
        have hnz : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (by linarith)
        field_simp [hnz]; ring
      exact horth_proj (W₁ (x, t))
    · simp only [W_vec, hx, ite_false, inner_zero_left]
  refine ⟨W_vec, hW_vec_cd, hW_vec_comp, hW_vec_orth, fun u hu_h hu_out ↦ ?_⟩
  have hu_mem : FtildeE F u ∈ K_img := ⟨circleProdLift u, ⟨hu_h, hu_out⟩, (FtildeE_eq F u).symm⟩
  have hS_ge : 1 ≤ S (FtildeE F u) := by
    have hcov := hs hu_mem
    simp only [mem_iUnion] at hcov
    obtain ⟨y, hy_s, hy_ball⟩ := hcov
    calc (1 : ℝ) = b y (FtildeE F u) :=
          (prodBump_eq_one_of_mem_closedBall y.1 _ _ (ball_subset_closedBall hy_ball)).symm
      _ ≤ ∑ y' ∈ s, b y' (FtildeE F u) :=
          Finset.single_le_sum (f := fun y' ↦ b y' (FtildeE F u))
            (fun y' _ ↦ prodBump_nonneg y'.1 _ _ _) hy_s
  have hterm_eq : ∀ y ∈ s, term y (FtildeE F u) = b y (FtildeE F u) • wSigma F u := by
    intro y _
    by_cases hmem : FtildeE F u ∈ O_of y.1 y.2
    · simp [term, hmem, hW_eq y.1 y.2 u hmem]
    · have hb0 : b y (FtildeE F u) = 0 :=
        prodBump_eq_zero_of_notMem_ball y.1 _ _ fun hb ↦
          hmem (hcb_sub y.1 y.2 (ball_subset_closedBall hb))
      simp [term, hmem, hb0]
  have hW₁_eq : W₁ (FtildeE F u) = wSigma F u := by
    simp only [W₁, Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 2 * S (FtildeE F u) - 1),
      Finset.sum_congr rfl hterm_eq, ← Finset.sum_smul]
    change (1 / S (FtildeE F u)) • (S (FtildeE F u) • wSigma F u) = wSigma F u
    rw [smul_smul, one_div_mul_cancel (by linarith : S (FtildeE F u) ≠ 0), one_smul]
  have hgt : 1 / 2 < ‖(FtildeE F u).1‖ := by
    change 1 / 2 < ‖Ftilde₁ F u‖
    rw [norm_Ftilde₁]
    norm_num
  simp only [W_vec, hgt, ite_true, hW₁_eq]
  change wSigma F u - (⟪wSigma F u, Ftilde₁ F u⟫_ℝ / ‖Ftilde₁ F u‖ ^ 2) • Ftilde₁ F u = wSigma F u
  simp [inner_wSigma_Ftilde₁_eq_zero F u]

end LiftedConcordance

/-! ### 4. Global Ambient Tangential Flow Avoiding Critical Balls -/

section TangentialFlow

local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "S3" => sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

variable {K₀ K₁ : SmoothCircleEmbedding (𝓡 3) S3}

private theorem exists_lifted_flow_field (F : Concordance K₀ K₁)
    {a b δ_pad : ℝ} (hδ_pad : 0 < δ_pad)
    {r : ℕ} (centers : Fin r → S3) (rad : Fin r → ℝ) (hrad : ∀ i, 0 < rad i)
    (hno : ∀ p ∈ criticalPoints ((𝓡 1).prod 𝓘(ℝ)) F.height,
      F.height p ∈ Icc (a - δ_pad) (b + δ_pad) → ∃ i, (F p).1 ∈ ball (centers i) (rad i))
    (W_vec : E4 × ℝ → E4)
    (hW_eq : ∀ u : ℝ × ℝ, htilde F u ∈ Icc (a - δ_pad) (b + δ_pad) →
      (∀ i, (F (circleProdLift u)).1 ∉ ball (centers i) (rad i)) →
      W_vec (FtildeE F u) = wSigma F u) :
    ∃ (v : ℝ × ℝ → ℝ × ℝ) (Kv : NNReal),
      LipschitzWith Kv v ∧
      ∀ u : ℝ × ℝ,
        fderiv ℝ (FtildeE F) u (v u) =
          ((spatialCutoff centers rad hrad (Ftilde₁ F u) * timeCutoff a b δ_pad (htilde F u)) •
              W_vec (FtildeE F u),
            spatialCutoff centers rad hrad (Ftilde₁ F u) * timeCutoff a b δ_pad (htilde F u)) := by
  let V_open : Set (ℝ × ℝ) :=
    {u | htilde F u ∈ Ioo (a - δ_pad) (b + δ_pad) ∧
      ∀ i, rad i < dist (Ftilde₁ F u) (centers i).1}
  let V_zero : Set (ℝ × ℝ) :=
    {u | htilde F u < a - δ_pad / 2 ∨ b + δ_pad / 2 < htilde F u ∨
      ∃ i, dist (Ftilde₁ F u) (centers i).1 < 3 * rad i / 2}
  have hV_open : IsOpen V_open := by
    have h2 : IsOpen {u : ℝ × ℝ | ∀ i, rad i < dist (Ftilde₁ F u) (centers i).1} := by
      rw [show {u : ℝ × ℝ | ∀ i, rad i < dist (Ftilde₁ F u) (centers i).1} =
        ⋂ i : Fin r, {u : ℝ × ℝ | rad i < dist (Ftilde₁ F u) (centers i).1} from by ext; simp]
      exact isOpen_iInter_of_finite fun i ↦
        isOpen_lt continuous_const ((contDiff_Ftilde₁ F).continuous.dist continuous_const)
    exact (isOpen_Ioo.preimage (contDiff_htilde F).continuous).inter h2
  have hV_zero : IsOpen V_zero := by
    have h3 : IsOpen {u : ℝ × ℝ | ∃ i, dist (Ftilde₁ F u) (centers i).1 < 3 * rad i / 2} := by
      rw [show {u : ℝ × ℝ | ∃ i, dist (Ftilde₁ F u) (centers i).1 < 3 * rad i / 2} =
        ⋃ i : Fin r, {u : ℝ × ℝ | dist (Ftilde₁ F u) (centers i).1 < 3 * rad i / 2} from by
          ext; simp]
      exact isOpen_iUnion fun i ↦
        isOpen_lt ((contDiff_Ftilde₁ F).continuous.dist continuous_const) continuous_const
    exact (isOpen_lt (contDiff_htilde F).continuous continuous_const).union
      ((isOpen_lt continuous_const (contDiff_htilde F).continuous).union h3)
  have hV_sub : V_open ⊆ Utilde F := by
    intro u ⟨hu_h, hu_d⟩ h0
    rw [← mem_criticalPoints_iff_fderiv_htilde_eq_zero] at h0
    obtain ⟨i, hi⟩ := hno (circleProdLift u) h0 (Ioo_subset_Icc_self hu_h)
    have hdi : dist (Ftilde₁ F u) (centers i).1 < rad i := by
      simpa [Ftilde₁, mem_ball, Subtype.dist_eq] using hi
    linarith [hu_d i]
  have hV_cov : ∀ u : ℝ × ℝ, u ∈ V_open ∨ u ∈ V_zero := by
    intro u
    by_cases h1 : htilde F u < a - δ_pad / 2
    · exact Or.inr (Or.inl h1)
    · by_cases h2 : b + δ_pad / 2 < htilde F u
      · exact Or.inr (Or.inr (Or.inl h2))
      · by_cases h3 : ∃ i, dist (Ftilde₁ F u) (centers i).1 < 3 * rad i / 2
        · exact Or.inr (Or.inr (Or.inr h3))
        · push Not at h1 h2 h3
          exact Or.inl ⟨⟨by linarith, by linarith⟩, fun i ↦ by linarith [h3 i, hrad i]⟩
  have hzero_coeff : ∀ u ∈ V_zero,
      spatialCutoff centers rad hrad (Ftilde₁ F u) * timeCutoff a b δ_pad (htilde F u) = 0 := by
    rintro u (h1 | h2 | ⟨i, hi⟩)
    · rw [timeCutoff_eq_zero_of_le hδ_pad h1.le, mul_zero]
    · rw [timeCutoff_eq_zero_of_ge hδ_pad h2.le, mul_zero]
    · rw [spatialCutoff_eq_zero_of_dist_le centers rad hrad hi.le, zero_mul]
  let v : ℝ × ℝ → ℝ × ℝ := fun u ↦
    if u ∈ V_open then
      (spatialCutoff centers rad hrad (Ftilde₁ F u) * timeCutoff a b δ_pad (htilde F u)) •
        vtilde F u
    else 0
  have hv_cd : ContDiff ℝ ∞ v := by
    rw [contDiff_iff_contDiffAt]
    intro u
    rcases hV_cov u with hu | hu
    · have hev : v =ᶠ[𝓝 u] fun w ↦
          (spatialCutoff centers rad hrad (Ftilde₁ F w) * timeCutoff a b δ_pad (htilde F w)) •
            vtilde F w := by
        filter_upwards [hV_open.mem_nhds hu] with w hw; simp [v, hw]
      have hsc : ContDiff ℝ ∞ (fun w ↦
          spatialCutoff centers rad hrad (Ftilde₁ F w) * timeCutoff a b δ_pad (htilde F w)) :=
        ((contDiff_spatialCutoff centers rad hrad).comp (contDiff_Ftilde₁ F)).mul
          ((contDiff_timeCutoff a b δ_pad).comp (contDiff_htilde F))
      exact (hsc.contDiffAt.smul
        ((contDiffOn_vtilde F).contDiffAt
          ((isOpen_Utilde F).mem_nhds (hV_sub hu)))).congr_of_eventuallyEq hev
    · have hev : v =ᶠ[𝓝 u] 0 := by
        filter_upwards [hV_zero.mem_nhds hu] with w hw; simp [v, hzero_coeff w hw]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  have hv_shift : ∀ (u : ℝ × ℝ) (m : ℤ), v (u.1 + m * (2 * Real.pi), u.2) = v u := by
    intro u m
    have hF1 : Ftilde₁ F (u.1 + m * (2 * Real.pi), u.2) = Ftilde₁ F u :=
      congrArg Prod.fst (FtildeE_shift F u m)
    have hh : htilde F (u.1 + m * (2 * Real.pi), u.2) = htilde F u :=
      congrArg Prod.snd (FtildeE_shift F u m)
    have hmem : (u.1 + m * (2 * Real.pi), u.2) ∈ V_open ↔ u ∈ V_open := by
      simp only [V_open, mem_ofPred_eq, hF1, hh]
    simp only [v, hmem, hF1, hh, vtilde_shift]
  have hpre_img : IsCompact (Prod.snd '' (F.height ⁻¹' Icc (a - δ_pad) (b + δ_pad))) :=
    (F.isProperMap_height.isCompact_preimage isCompact_Icc).image continuous_snd
  obtain ⟨B₀, hB₀⟩ := hpre_img.isBounded.subset_closedBall (0 : ℝ)
  let B : ℝ := max B₀ 0
  have hv_zero_large : ∀ u : ℝ × ℝ, B < |u.2| → v u = 0 := by
    intro u hu
    have hnot : u ∉ V_open := fun ⟨hh, _⟩ ↦ by
      have hle : |u.2| ≤ B₀ := by
        simpa [circleProdLift, mem_closedBall, dist_zero_right, Real.norm_eq_abs] using
          hB₀ ⟨circleProdLift u, Ioo_subset_Icc_self hh, rfl⟩
      linarith [le_max_left B₀ 0]
    simp [v, hnot]
  let Q : Set (ℝ × ℝ) := Icc 0 (2 * Real.pi) ×ˢ Icc (-B - 1) (B + 1)
  obtain ⟨K₀, hK₀⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (hv_cd.continuous_fderiv (by simp)).continuousOn (s := Q)
  let Kv : NNReal := Real.toNNReal (max K₀ 0)
  have hv_lip : LipschitzWith Kv v := by
    refine lipschitzWith_of_nnNorm_fderiv_le (hv_cd.differentiable (by simp)) fun u ↦ ?_
    change ‖fderiv ℝ v u‖ ≤ (Kv : ℝ)
    have hKv : max K₀ 0 ≤ (Kv : ℝ) := by simp [Kv]
    by_cases hu : B < |u.2|
    · have hev : v =ᶠ[𝓝 u] 0 := by
        filter_upwards [(isOpen_lt continuous_const
          (continuous_abs.comp continuous_snd)).mem_nhds hu] with w hw
        exact hv_zero_large w hw
      have hfd0 : fderiv ℝ v u = 0 := by
        rw [hev.fderiv_eq]; exact (hasFDerivAt_const (0 : ℝ × ℝ) u).fderiv
      rw [hfd0, norm_zero]
      exact (le_max_right K₀ 0).trans hKv
    · push Not at hu
      have h2pi : 0 < 2 * Real.pi := Real.two_pi_pos
      let m : ℤ := ⌊u.1 / (2 * Real.pi)⌋
      let u' : ℝ × ℝ := (u.1 - m * (2 * Real.pi), u.2)
      have hu'Q : u' ∈ Q := by
        refine ⟨⟨?_, ?_⟩, ⟨by linarith [(abs_le.1 hu).1], by linarith [(abs_le.1 hu).2]⟩⟩
        · have hmul := (mul_le_mul_iff_of_pos_right h2pi).2 (Int.floor_le (u.1 / (2 * Real.pi)))
          rw [div_mul_cancel₀ _ h2pi.ne'] at hmul; linarith
        · have hmul := (mul_lt_mul_iff_of_pos_right h2pi).2
            (Int.lt_floor_add_one (u.1 / (2 * Real.pi)))
          rw [div_mul_cancel₀ _ h2pi.ne'] at hmul; linarith
      have hfd_eq : fderiv ℝ v u = fderiv ℝ v u' := by
        rw [show u = (u'.1 + m * (2 * Real.pi), u'.2) from by ext <;> simp [u']]
        exact fderiv_shift_eq (hv_cd.differentiable (by simp)) m (fun w ↦ hv_shift w m) u'
      rw [hfd_eq]
      exact ((hK₀ u' hu'Q).trans (le_max_left K₀ 0)).trans hKv
  refine ⟨v, Kv, hv_lip, fun u ↦ ?_⟩
  have hF_fd : fderiv ℝ (FtildeE F) u =
      (fderiv ℝ (Ftilde₁ F) u).prod (fderiv ℝ (htilde F) u) :=
    (((contDiff_Ftilde₁ F).differentiable (by simp) u).hasFDerivAt.prodMk
      ((contDiff_htilde F).differentiable (by simp) u).hasFDerivAt).fderiv
  by_cases hu : u ∈ V_open
  · simp only [v, hu, ite_true]
    rw [map_smul, hF_fd, ContinuousLinearMap.prod_apply, fderiv_htilde_vtilde (hV_sub hu)]
    have hW : W_vec (FtildeE F u) = wSigma F u := by
      refine hW_eq u (Ioo_subset_Icc_self hu.1) fun i hi ↦ ?_
      have hdi : dist (Ftilde₁ F u) (centers i).1 < rad i := by
        simpa [Ftilde₁, mem_ball, Subtype.dist_eq] using hi
      linarith [hu.2 i]
    rw [hW]
    exact Prod.ext rfl (by simp)
  · have hc0 := hzero_coeff u ((hV_cov u).resolve_left hu)
    simp [v, hu, hc0]; rfl

/-- Existence of a global ambient tangential flow on `S³ × ℝ` preserving `(Set.range F)ᶜ`,
monotone in height, uniformly Lipschitz in time along the `S³` factor, and advancing height at
unit speed outside `2`-dilated balls around critical points in `[a, b]`. -/
theorem exists_tangentialFlow_avoidingBalls
    (F : Concordance K₀ K₁) {a b : ℝ} (hab : a < b)
    {r : ℕ} (centers : Fin r → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (rad : Fin r → ℝ)
    (hrad : ∀ i, 0 < rad i)
    (hreg : ∀ p ∈ criticalPoints ((𝓡 1).prod 𝓘(ℝ)) F.height,
      F.height p ∈ Set.Icc a b → ∃ i, (F p).1 ∈ Metric.ball (centers i) (rad i)) :
    ∃ (Φ : ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × ℝ →
          sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × ℝ) (M : ℝ),
      0 ≤ M ∧
      (Continuous fun p : ℝ × (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × ℝ) ↦ Φ p.1 p.2) ∧
      (∀ q, Φ 0 q = q) ∧
      (∀ τ q, q ∉ Set.range F → Φ τ q ∉ Set.range F) ∧
      (∀ q, Monotone fun τ ↦ (Φ τ q).2) ∧
      (∀ τ₁ τ₂ q, dist (Φ τ₁ q).1 (Φ τ₂ q).1 ≤ M * |τ₁ - τ₂|) ∧
      (∀ {t₁ t₀ : ℝ}, a ≤ t₁ → t₀ ≤ b → ∀ q, t₁ < q.2 → ∀ T : ℝ, 0 ≤ T →
        (Φ T q).2 ≤ t₀ → t₀ - t₁ < T →
        ∃ s ∈ Set.Icc 0 T, ∃ i, (Φ s q).1 ∈ Metric.ball (centers i) (2 * rad i)) := by
  obtain ⟨δ_pad, hδ_pad, hno⟩ := exists_pad_no_crit F hab centers rad hreg
  obtain ⟨W_vec, hW_cd, hW_comp, hW_orth, hW_eq⟩ :=
    exists_global_tangential_extension F centers rad hno
  obtain ⟨v, Kv, hv_lip, hv_push⟩ :=
    exists_lifted_flow_field F hδ_pad centers rad hrad hno W_vec hW_eq
  let X : E4 × ℝ → E4 × ℝ := fun y ↦
    ((spatialCutoff centers rad hrad y.1 * timeCutoff a b δ_pad y.2) • W_vec y,
      spatialCutoff centers rad hrad y.1 * timeCutoff a b δ_pad y.2)
  have hX_cd : ContDiff ℝ ∞ X :=
    ((((contDiff_spatialCutoff centers rad hrad).comp contDiff_fst).mul
      ((contDiff_timeCutoff a b δ_pad).comp contDiff_snd)).smul hW_cd).prodMk
      (((contDiff_spatialCutoff centers rad hrad).comp contDiff_fst).mul
        ((contDiff_timeCutoff a b δ_pad).comp contDiff_snd))
  have hX_comp : HasCompactSupport X := by
    refine HasCompactSupport.of_support_subset_isCompact
      ((isCompact_closedBall (0 : E4) 3).prod
        (isCompact_Icc (a := a - δ_pad / 2) (b := b + δ_pad / 2))) fun y hy ↦ ?_
    by_contra hnot
    rw [mem_prod, not_and_or] at hnot
    have hc0 : spatialCutoff centers rad hrad y.1 * timeCutoff a b δ_pad y.2 = 0 := by
      rcases hnot with h1 | h2
      · rw [mem_closedBall, dist_zero_right, not_le] at h1
        rw [spatialCutoff_eq_zero_of_three_le_norm centers rad hrad h1.le, zero_mul]
      · rw [mem_Icc, not_and_or, not_le, not_le] at h2
        rcases h2 with h2a | h2b
        · rw [timeCutoff_eq_zero_of_le hδ_pad h2a.le, mul_zero]
        · rw [timeCutoff_eq_zero_of_ge hδ_pad h2b.le, mul_zero]
    exact hy (by simp [X, hc0])
  obtain ⟨KX, hX_lip⟩ := hX_cd.lipschitzWith_of_hasCompactSupport hX_comp (by simp)
  let sol : (E4 × ℝ) → ℝ → E4 × ℝ := ODE.globalSolution X hX_lip
  have hnorm_one : ∀ (q : S3 × ℝ) (τ : ℝ), ‖(sol (sphereProdCoe q) τ).1‖ = 1 := by
    intro q τ
    have hnsq_deriv : ∀ s : ℝ,
        HasDerivAt (fun r ↦ ⟪(sol (sphereProdCoe q) r).1, (sol (sphereProdCoe q) r).1⟫_ℝ) 0 s := by
      intro s
      have hs1 : HasDerivAt (fun r ↦ (sol (sphereProdCoe q) r).1)
          (X (sol (sphereProdCoe q) s)).1 s :=
        (ContinuousLinearMap.fst ℝ E4 ℝ).hasFDerivAt.comp_hasDerivAt s
          (ODE.hasDerivAt_globalSolution X hX_lip (sphereProdCoe q) s)
      have hsingle : ⟪(X (sol (sphereProdCoe q) s)).1, (sol (sphereProdCoe q) s).1⟫_ℝ = 0 := by
        dsimp only [X]
        rw [inner_smul_left, RCLike.conj_to_real]
        simp [hW_orth (sol (sphereProdCoe q) s).1 (sol (sphereProdCoe q) s).2]
      have hsingle' : ⟪(sol (sphereProdCoe q) s).1, (X (sol (sphereProdCoe q) s)).1⟫_ℝ = 0 := by
        rw [real_inner_comm]; exact hsingle
      have h0 : ⟪(sol (sphereProdCoe q) s).1, (X (sol (sphereProdCoe q) s)).1⟫_ℝ +
          ⟪(X (sol (sphereProdCoe q) s)).1, (sol (sphereProdCoe q) s).1⟫_ℝ = 0 := by
        rw [hsingle', hsingle, add_zero]
      simpa [h0] using hs1.inner ℝ hs1
    have hconst := is_const_of_deriv_eq_zero (fun s ↦ (hnsq_deriv s).differentiableAt)
      (fun s ↦ (hnsq_deriv s).deriv) τ 0
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hconst
    dsimp only [sol] at hconst
    rw [ODE.globalSolution_zero] at hconst
    have hq1 : ‖(sphereProdCoe q).1‖ = 1 := mem_sphere_zero_iff_norm.1 q.1.2
    rw [hq1, one_pow] at hconst
    nlinarith [norm_nonneg (sol (sphereProdCoe q) τ).1]
  let Φ : ℝ → S3 × ℝ → S3 × ℝ := fun τ q ↦
    (⟨(sol (sphereProdCoe q) τ).1, mem_sphere_zero_iff_norm.2 (hnorm_one q τ)⟩,
      (sol (sphereProdCoe q) τ).2)
  have hΦ_cont : Continuous fun p : ℝ × (S3 × ℝ) ↦ Φ p.1 p.2 := by
    have hsol_cont : Continuous fun p : ℝ × (S3 × ℝ) ↦ sol (sphereProdCoe p.2) p.1 :=
      (ODE.continuous_globalSolution X hX_lip).comp
        (continuous_fst.prodMk
          ((continuous_subtype_val.prodMap continuous_id).comp continuous_snd))
    exact (continuous_fst.comp hsol_cont).subtype_mk _ |>.prodMk (continuous_snd.comp hsol_cont)
  have hΦ_zero : ∀ q, Φ 0 q = q := fun q ↦ by
    have h0 := ODE.globalSolution_zero X hX_lip (sphereProdCoe q)
    refine Prod.ext (Subtype.ext (congrArg (Prod.fst : E4 × ℝ → E4) h0))
      (congrArg (Prod.snd : E4 × ℝ → ℝ) h0)
  have hΦ_add : ∀ τ₁ τ₂ q, Φ (τ₁ + τ₂) q = Φ τ₂ (Φ τ₁ q) := fun τ₁ τ₂ q ↦ by
    have h := ODE.globalSolution_add X hX_lip (sphereProdCoe q) τ₁ τ₂
    refine Prod.ext (Subtype.ext (congrArg (Prod.fst : E4 × ℝ → E4) h))
      (congrArg (Prod.snd : E4 × ℝ → ℝ) h)
  have hΦ_pres_range : ∀ τ (p : Circle × ℝ), Φ τ (F p) ∈ Set.range F := by
    intro τ p
    obtain ⟨θ, hθ⟩ := Circle.exp_surjective p.1
    let u₀ : ℝ × ℝ := (θ, p.2)
    have hu₀ : circleProdLift u₀ = p := Prod.ext hθ rfl
    let u_sol : ℝ → ℝ × ℝ := ODE.globalSolution v hv_lip u₀
    have hderiv : ∀ s : ℝ, HasDerivAt (fun r ↦ FtildeE F (u_sol r))
        (X (FtildeE F (u_sol s))) s := fun s ↦ by
      have hf := ((contDiff_FtildeE F).differentiable (by simp) (u_sol s)).hasFDerivAt
      have hcomp := hf.comp_hasDerivAt s (ODE.hasDerivAt_globalSolution v hv_lip u₀ s)
      rwa [hv_push (u_sol s)] at hcomp
    have h0 : FtildeE F (u_sol 0) = sphereProdCoe (F p) := by
      dsimp only [u_sol]
      rw [ODE.globalSolution_zero, FtildeE_eq, hu₀]
    have hτ : FtildeE F (u_sol τ) = sol (sphereProdCoe (F p)) τ := by
      have := congrFun (ODE.eq_globalSolution X hX_lip hderiv) τ
      rwa [h0] at this
    refine ⟨circleProdLift (u_sol τ), ?_⟩
    apply Prod.ext
    · apply Subtype.ext
      exact congrArg Prod.fst hτ
    · simpa [FtildeE, htilde, F.height_def] using congrArg Prod.snd hτ
  have hΦ_pres_compl : ∀ τ q, q ∉ Set.range F → Φ τ q ∉ Set.range F := by
    intro τ q hq ⟨p, hp⟩
    have hback := hΦ_pres_range (-τ) p
    rw [hp, ← hΦ_add, add_neg_cancel, hΦ_zero] at hback
    exact hq hback
  have hΦ_mono : ∀ q, Monotone fun τ ↦ (Φ τ q).2 := fun q ↦ by
    have hd : ∀ τ, HasDerivAt (fun s ↦ (Φ s q).2)
        (spatialCutoff centers rad hrad (sol (sphereProdCoe q) τ).1 *
          timeCutoff a b δ_pad (sol (sphereProdCoe q) τ).2) τ := fun τ ↦
      (ContinuousLinearMap.snd ℝ E4 ℝ).hasFDerivAt.comp_hasDerivAt τ
        (ODE.hasDerivAt_globalSolution X hX_lip (sphereProdCoe q) τ)
    refine monotone_of_deriv_nonneg (fun τ ↦ (hd τ).differentiableAt) fun τ ↦ ?_
    rw [(hd τ).deriv]
    exact mul_nonneg (spatialCutoff_mem_Icc centers rad hrad _).1
      (timeCutoff_mem_Icc a b δ_pad _).1
  obtain ⟨M₀, hM₀⟩ := hW_comp.exists_bound_of_continuous hW_cd.continuous
  let M : ℝ := max M₀ 0
  have hM_nonneg : 0 ≤ M := le_max_right M₀ 0
  have hΦ_lip : ∀ τ₁ τ₂ q, dist (Φ τ₁ q).1 (Φ τ₂ q).1 ≤ M * |τ₁ - τ₂| := by
    intro τ₁ τ₂ q
    let f : ℝ → E4 := fun τ ↦ (sol (sphereProdCoe q) τ).1
    have hf_d : ∀ τ, HasDerivAt f
        ((spatialCutoff centers rad hrad (sol (sphereProdCoe q) τ).1 *
          timeCutoff a b δ_pad (sol (sphereProdCoe q) τ).2) •
            W_vec (sol (sphereProdCoe q) τ)) τ := fun τ ↦
      (ContinuousLinearMap.fst ℝ E4 ℝ).hasFDerivAt.comp_hasDerivAt τ
        (ODE.hasDerivAt_globalSolution X hX_lip (sphereProdCoe q) τ)
    have hlip : LipschitzWith (Real.toNNReal M) f := by
      refine lipschitzWith_of_nnNorm_deriv_le (fun τ ↦ (hf_d τ).differentiableAt) fun τ ↦ ?_
      change ‖deriv f τ‖ ≤ (Real.toNNReal M : ℝ)
      rw [Real.coe_toNNReal M hM_nonneg, (hf_d τ).deriv, norm_smul, Real.norm_eq_abs]
      have hβ := spatialCutoff_mem_Icc centers rad hrad (sol (sphereProdCoe q) τ).1
      have hγ := timeCutoff_mem_Icc a b δ_pad (sol (sphereProdCoe q) τ).2
      have habs : |spatialCutoff centers rad hrad (sol (sphereProdCoe q) τ).1 *
          timeCutoff a b δ_pad (sol (sphereProdCoe q) τ).2| ≤ 1 := by
        rw [abs_of_nonneg (mul_nonneg hβ.1 hγ.1)]; nlinarith [hβ.1, hβ.2, hγ.1, hγ.2]
      calc _ ≤ 1 * M := mul_le_mul habs ((hM₀ _).trans (le_max_left M₀ 0)) (norm_nonneg _)
              (by norm_num)
        _ = M := one_mul M
    simpa [f, Φ, Subtype.dist_eq, Real.coe_toNNReal M hM_nonneg, Real.dist_eq] using
      hlip.dist_le_mul τ₁ τ₂
  have hΦ_hit : ∀ {t₁ t₀ : ℝ}, a ≤ t₁ → t₀ ≤ b → ∀ q, t₁ < q.2 → ∀ T : ℝ, 0 ≤ T →
      (Φ T q).2 ≤ t₀ → t₀ - t₁ < T →
      ∃ s ∈ Set.Icc 0 T, ∃ i, (Φ s q).1 ∈ Metric.ball (centers i) (2 * rad i) := by
    intro t₁ t₀ ht₁ ht₀ q hq2 T hT hΦT hTgt
    by_contra hnone
    push Not at hnone
    have hderiv1 : ∀ s ∈ uIcc (0 : ℝ) T, HasDerivAt (fun r ↦ (Φ r q).2) 1 s := by
      intro s hs
      rw [Set.uIcc_of_le hT] at hs
      have hd : HasDerivAt (fun r ↦ (Φ r q).2)
          (spatialCutoff centers rad hrad (sol (sphereProdCoe q) s).1 *
            timeCutoff a b δ_pad (sol (sphereProdCoe q) s).2) s :=
        (ContinuousLinearMap.snd ℝ E4 ℝ).hasFDerivAt.comp_hasDerivAt s
          (ODE.hasDerivAt_globalSolution X hX_lip (sphereProdCoe q) s)
      have hβ1 : spatialCutoff centers rad hrad (sol (sphereProdCoe q) s).1 = 1 :=
        spatialCutoff_eq_one_of_norm_le_two_and_forall_le_dist centers rad hrad
          (by rw [hnorm_one q s]; norm_num) fun i ↦ by
            simpa [Φ, mem_ball, Subtype.dist_eq, not_lt] using hnone s hs i
      have hts : (Φ s q).2 ∈ Icc a b :=
        ⟨by linarith [show q.2 ≤ (Φ s q).2 by simpa [hΦ_zero] using hΦ_mono q hs.1],
         by linarith [hΦ_mono q hs.2]⟩
      have hγ1 : timeCutoff a b δ_pad (sol (sphereProdCoe q) s).2 = 1 :=
        timeCutoff_eq_one_of_mem_Icc hδ_pad hts
      simpa [hβ1, hγ1] using hd
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv1 intervalIntegrable_const
    simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero, hΦ_zero] at hint
    linarith
  exact ⟨Φ, M, hM_nonneg, hΦ_cont, hΦ_zero, hΦ_pres_compl, hΦ_mono, hΦ_lip, hΦ_hit⟩

end TangentialFlow

/-! ### 5. Homotopy Retraction Corollaries -/

section HomotopyRetractions

variable {K₀ K₁ : SmoothCircleEmbedding (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}

/-- Across a regular slab `[a, b]` containing no critical values of `F.height`, the superlevel
complement `superlevelCompl F a` homotopy-retracts into `superlevelCompl F b`. -/
theorem exists_homotopy_retract_superlevelCompl_of_no_crit
    (F : Concordance K₀ K₁) {a b : ℝ} (hab : a < b)
    (hreg : ∀ p ∈ criticalPoints ((𝓡 1).prod 𝓘(ℝ)) F.height, F.height p ∉ Set.Icc a b) :
    ∃ (f : C(↥(superlevelCompl F a), ↥(superlevelCompl F b))),
      Nonempty (((ContinuousMap.inclusion (superlevelCompl_anti F hab.le)).comp f).Homotopy
        (ContinuousMap.id ↥(superlevelCompl F a))) := by
  obtain ⟨Φ, _, _, hΦ_cont, hΦ_zero, hΦ_compl, hΦ_mono, _, hΦ_hit⟩ :=
    exists_tangentialFlow_avoidingBalls F hab (r := 0) Fin.elim0 Fin.elim0
      (fun i ↦ Fin.elim0 i) (fun p hp hIcc ↦ False.elim (hreg p hp hIcc))
  set T : ℝ := (b - a) + 1 with hT_def
  have hT_nonneg : 0 ≤ T := by linarith
  have hΦ_stay : ∀ (τ : ℝ) (q : ↥(superlevelCompl F a)),
      0 ≤ τ → Φ τ q.1 ∈ superlevelCompl F a := fun τ q hτ ↦
    ⟨hΦ_compl τ q.1 q.2.1,
      by linarith [q.2.2, show q.1.2 ≤ (Φ τ q.1).2 by simpa [hΦ_zero] using hΦ_mono q.1 hτ]⟩
  have hΦ_top : ∀ q : ↥(superlevelCompl F a), Φ T q.1 ∈ superlevelCompl F b := by
    intro q
    refine ⟨hΦ_compl T q.1 q.2.1, ?_⟩
    by_contra hle
    rw [not_lt] at hle
    obtain ⟨_, _, i, _⟩ := hΦ_hit le_rfl le_rfl q.1 q.2.2 T hT_nonneg hle (by linarith)
    exact Fin.elim0 i
  let f : C(↥(superlevelCompl F a), ↥(superlevelCompl F b)) :=
    { toFun q := ⟨Φ T q.1, hΦ_top q⟩
      continuous_toFun :=
        (hΦ_cont.comp (continuous_const.prodMk continuous_subtype_val)).subtype_mk _ }
  refine ⟨f, ⟨{
    toFun := fun p ↦ ⟨Φ ((1 - (p.1 : ℝ)) * T) p.2.1,
      hΦ_stay _ p.2 (mul_nonneg (sub_nonneg.2 p.1.2.2) hT_nonneg)⟩
    continuous_toFun := (hΦ_cont.comp
      (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
        continuous_const).prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _
    map_zero_left := fun q ↦ Subtype.ext (by simp [f])
    map_one_left := fun q ↦ Subtype.ext (by simp [hΦ_zero]) }⟩⟩

/-- Across an isolated critical level `c` with finitely many critical points covered by open
neighborhoods `V i` lying above height `t₂ < c`, for all sufficiently small `t₀ > c` the superlevel
complement `superlevelCompl F t₂` homotopy-retracts into
`superlevelCompl F t₀ ∪ ⋃ i, (V i \ range F)`. -/
theorem exists_homotopy_retract_across_criticalLevel
    (F : Concordance K₀ K₁) {c δ : ℝ} (hδ : 0 < δ)
    (hiso : ∀ p ∈ criticalPoints ((𝓡 1).prod 𝓘(ℝ)) F.height,
      F.height p ∈ Set.Icc (c - δ) (c + δ) → F.height p = c)
    {r : ℕ} (pts : Fin r → Circle × ℝ)
    (hpts : ∀ p ∈ criticalPoints ((𝓡 1).prod 𝓘(ℝ)) F.height, F.height p = c → ∃ i, p = pts i)
    (V : Fin r → Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × ℝ))
    (hV_open : ∀ i, IsOpen (V i)) (hV_mem : ∀ i, F (pts i) ∈ V i)
    {t₂ : ℝ} (ht₂_ge : c - δ ≤ t₂) (ht₂_lt : t₂ < c)
    (hV_above : ∀ i, ∀ q ∈ V i, t₂ < q.2) :
    ∃ η : ℝ, 0 < η ∧ η < δ ∧
      ∀ {t₀ : ℝ}, (ht₀ : c < t₀) → t₀ < c + η →
        let W : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × ℝ) :=
          superlevelCompl F t₀ ∪ ⋃ i, (V i ∩ (Set.range F)ᶜ)
        have hW : W ⊆ superlevelCompl F t₂ := by
          rintro q (hq | hq)
          · exact superlevelCompl_anti F (by linarith) hq
          · rcases Set.mem_iUnion.mp hq with ⟨i, hqi, hqF⟩
            exact ⟨hqF, hV_above i q hqi⟩
        ∃ f : C(↥(superlevelCompl F t₂), ↥W),
          Nonempty (((ContinuousMap.inclusion hW).comp f).Homotopy
            (ContinuousMap.id ↥(superlevelCompl F t₂))) := by
  classical
  let Ic : Finset (Fin r) := Finset.univ.filter fun i ↦ F.height (pts i) = c
  let e : Fin Ic.card ≃ ↥Ic := (Fintype.equivFinOfCardEq (Fintype.card_coe Ic)).symm
  have hrad_ex : ∀ j : Fin Ic.card, ∃ ρ : ℝ, 0 < ρ ∧
      ball (F (pts (e j).1)).1 (3 * ρ) ×ˢ ball c (3 * ρ) ⊆ V (e j).1 := fun j ↦ by
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (hV_open (e j).1) _ (hV_mem (e j).1)
    have hhc : (F (pts (e j).1)).2 = c := by
      have hfilt := (Finset.mem_filter.1 (e j).2).2; rwa [F.height_def] at hfilt
    refine ⟨ε / 4, by linarith, fun q ⟨hq1, hq2⟩ ↦ hball ?_⟩
    rw [mem_ball, Prod.dist_eq, max_lt_iff]
    rw [mem_ball] at hq1 hq2
    exact ⟨by linarith, by rw [hhc]; linarith⟩
  choose rad' hrad'_pos hrad'_sub using hrad_ex
  let centers' : Fin Ic.card → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    fun j ↦ (F (pts (e j).1)).1
  have hreg : ∀ p ∈ criticalPoints ((𝓡 1).prod 𝓘(ℝ)) F.height,
      F.height p ∈ Icc (c - δ / 2) (c + δ / 2) → ∃ j, (F p).1 ∈ ball (centers' j) (rad' j) := by
    intro p hcrit hp
    have hpc : F.height p = c := hiso p hcrit ⟨by linarith [hp.1], by linarith [hp.2]⟩
    obtain ⟨i, rfl⟩ := hpts p hcrit hpc
    refine ⟨e.symm ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, hpc⟩⟩, ?_⟩
    simp [centers', hrad'_pos]
  obtain ⟨Φ, M, hM_nonneg, hΦ_cont, hΦ_zero, hΦ_compl, hΦ_mono, hΦ_lip, hΦ_hit⟩ :=
    exists_tangentialFlow_avoidingBalls F (by linarith : c - δ / 2 < c + δ / 2)
      centers' rad' hrad'_pos hreg
  have hρ₀ : ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ j : Fin Ic.card, ρ₀ ≤ rad' j := by
    by_cases hne : (Finset.univ : Finset (Fin Ic.card)).Nonempty
    · obtain ⟨j₀, _, hj₀⟩ := Finset.exists_min_image Finset.univ rad' hne
      exact ⟨rad' j₀, hrad'_pos j₀, fun j ↦ hj₀ j (Finset.mem_univ j)⟩
    · exact ⟨1, zero_lt_one, fun j ↦ False.elim (hne ⟨j, Finset.mem_univ j⟩)⟩
  obtain ⟨ρ₀, hρ₀_pos, hρ₀_le⟩ := hρ₀
  set η : ℝ := min (min (δ / 2) (c - t₂)) (min (ρ₀ / 3) (ρ₀ / (3 * (M + 1))))
  have hη_pos : 0 < η :=
    lt_min (lt_min (half_pos hδ) (by linarith))
      (lt_min (by linarith) (div_pos hρ₀_pos (by linarith)))
  have hη_lt_δ2 : η ≤ δ / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hη_le_ct₂ : η ≤ c - t₂ := (min_le_left _ _).trans (min_le_right _ _)
  have hη_le_ρ : η ≤ ρ₀ / 3 := (min_le_right _ _).trans (min_le_left _ _)
  have hη_le_M : η ≤ ρ₀ / (3 * (M + 1)) := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨η, hη_pos, by linarith, ?_⟩
  intro t₀ ht₀_gt ht₀_lt W hW
  set t₁ : ℝ := c - η / 2 with ht₁_def
  have ht₂_lt_t₁ : t₂ < t₁ := by linarith
  have hreg_low : ∀ p ∈ criticalPoints ((𝓡 1).prod 𝓘(ℝ)) F.height, F.height p ∉ Icc t₂ t₁ := by
    intro p hcrit hp
    have hpc : F.height p = c := hiso p hcrit ⟨by linarith [hp.1], by linarith [hp.2]⟩
    linarith [hp.2]
  obtain ⟨g, ⟨H_low⟩⟩ := exists_homotopy_retract_superlevelCompl_of_no_crit F ht₂_lt_t₁ hreg_low
  set T : ℝ := 2 * η with hT_def
  have hT_nonneg : 0 ≤ T := by linarith
  have hΦ_mem_W : ∀ q : ↥(superlevelCompl F t₁), Φ T q.1 ∈ W := by
    intro q
    by_cases hgt : t₀ < (Φ T q.1).2
    · exact Or.inl ⟨hΦ_compl T q.1 q.2.1, hgt⟩
    · rw [not_lt] at hgt
      obtain ⟨s, hs, j, hj⟩ := hΦ_hit (by linarith) (by linarith) q.1 q.2.2 T hT_nonneg hgt
        (by linarith)
      refine Or.inr (mem_iUnion.2 ⟨(e j).1, hrad'_sub j ⟨?_, ?_⟩, hΦ_compl T q.1 q.2.1⟩)
      · rw [mem_ball] at hj ⊢
        have hTs : |T - s| ≤ T := by rw [abs_of_nonneg (by linarith [hs.2])]; linarith [hs.1]
        have hMT : M * T < ρ₀ := by
          have h1 := (le_div_iff₀ (by linarith : 0 < 3 * (M + 1))).1 hη_le_M
          nlinarith
        calc dist (Φ T q.1).1 (F (pts (e j).1)).1
            ≤ dist (Φ T q.1).1 (Φ s q.1).1 + dist (Φ s q.1).1 (centers' j) := dist_triangle _ _ _
          _ < M * |T - s| + 2 * rad' j := add_lt_add_of_le_of_lt (hΦ_lip T s q.1) hj
          _ ≤ M * T + 2 * rad' j := by nlinarith [hM_nonneg, hTs]
          _ < ρ₀ + 2 * rad' j := by linarith
          _ ≤ 3 * rad' j := by linarith [hρ₀_le j]
      · rw [mem_ball, Real.dist_eq]
        have hge : q.1.2 ≤ (Φ T q.1).2 := by simpa [hΦ_zero] using hΦ_mono q.1 hT_nonneg
        have hlt1 : |(Φ T q.1).2 - c| < η := abs_lt.2 ⟨by linarith [q.2.2], by linarith⟩
        linarith [hρ₀_le j]
  let f₁ : C(↥(superlevelCompl F t₁), ↥W) :=
    { toFun q := ⟨Φ T q.1, hΦ_mem_W q⟩
      continuous_toFun :=
        (hΦ_cont.comp (continuous_const.prodMk continuous_subtype_val)).subtype_mk _ }
  let f : C(↥(superlevelCompl F t₂), ↥W) := f₁.comp g
  have hΦ_stay2 : ∀ (τ : ℝ) (q : ↥(superlevelCompl F t₂)),
      0 ≤ τ → Φ τ (g q).1 ∈ superlevelCompl F t₂ := fun τ q hτ ↦
    ⟨hΦ_compl τ (g q).1 (g q).2.1,
      by linarith [(g q).2.2, ht₂_lt_t₁,
        show (g q).1.2 ≤ (Φ τ (g q).1).2 by simpa [hΦ_zero] using hΦ_mono (g q).1 hτ]⟩
  let H_top : ((ContinuousMap.inclusion hW).comp f).Homotopy
      ((ContinuousMap.inclusion (superlevelCompl_anti F ht₂_lt_t₁.le)).comp g) :=
    { toFun := fun p ↦ ⟨Φ ((1 - (p.1 : ℝ)) * T) (g p.2).1,
        hΦ_stay2 _ p.2 (mul_nonneg (sub_nonneg.2 p.1.2.2) hT_nonneg)⟩
      continuous_toFun := (hΦ_cont.comp
        (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
          continuous_const).prodMk
            (continuous_subtype_val.comp (g.continuous.comp continuous_snd)))).subtype_mk _
      map_zero_left := fun q ↦ Subtype.ext (by simp [f, f₁])
      map_one_left := fun q ↦ Subtype.ext (by simp [hΦ_zero]) }
  exact ⟨f, ⟨H_top.trans H_low⟩⟩

end HomotopyRetractions

end KnotTheory.Slice
