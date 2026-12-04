module

public import PaperLib.Geometry.Riemannian.MatrixMetric
public import PaperLib.Optimization.Control.ContractionMetric
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Instances.Matrix
import TauCeti.Geometry.Manifold.Riemannian.ArcLength
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Minimizing

/-!
# Coordinate Riemannian Path Energy and Minimizing Matrix Geodesics

Coordinate-geometric foundations for smooth positive-definite matrix metric fields on
`EuclideanSpace ℝ (Fin n)`: coordinate path energy on `[0, 1]`, distance-squared lower bounds,
energy-minimizing constant-speed geodesics via Hopf–Rinow completeness, explicit straight-line
minimizers for constant metrics, and the variational minimum geodesic energy function together with
its uniform spectral sandwich bounds under standard Lean axioms.

## Main declarations

- **Coordinate path energy and minimizing geodesics**:
  `Dynamics.matrixPathEnergy`, `Dynamics.matrixPathEnergy_def`, `Dynamics.matrixPathEnergy_const`,
  `Dynamics.matrixPathEnergy_nonneg`, `Dynamics.dist_sq_matrixRiemannianMetric_le_matrixPathEnergy`,
  `Dynamics.IsMinimizingMatrixGeodesic`, `Dynamics.isMinimizingMatrixGeodesic_def`,
  `Dynamics.isMinimizingMatrixGeodesic_iff`, `Dynamics.exists_isMinimizingMatrixGeodesic`,
  `Dynamics.isMinimizingMatrixGeodesic_lineMap_of_const`.
- **Minimum geodesic energy value function**:
  `Dynamics.minGeodesicEnergy`, `Dynamics.minGeodesicEnergy_def`,
  `Dynamics.minGeodesicEnergy_le_matrixPathEnergy`, `Dynamics.minGeodesicEnergy_nonneg`,
  `Dynamics.minGeodesicEnergy_self`, `Dynamics.IsMinimizingMatrixGeodesic.minGeodesicEnergy_eq`,
  `Dynamics.minGeodesicEnergy_const_posDef`, `Dynamics.minGeodesicEnergy_eq_dist_sq`,
  `Dynamics.minGeodesicEnergy_bounds`.
-/

public section

noncomputable section

open Bundle Filter Function Manifold MeasureTheory Set Topology
open scoped ContDiff ENNReal Manifold Matrix MatrixOrder Topology

namespace Dynamics

private lemma continuousOn_finsetSum {ι X E : Type*} [TopologicalSpace X] [AddCommMonoid E]
    [TopologicalSpace E] [ContinuousAdd E] (s : Finset ι) {f : ι → X → E} {T : Set X}
    (hf : ∀ i ∈ s, ContinuousOn (f i) T) : ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) T := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuousOn_const]
  | @insert a r ha ih =>
    exact ((hf a (Finset.mem_insert_self a r)).add (ih fun i hi ↦
      hf i (Finset.mem_insert_of_mem hi))).congr fun x _ ↦ by simp [Finset.sum_insert ha]

private lemma dotProduct_mulVec_ofLp_eq_sum {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℝ) (v w : EuclideanSpace ℝ (Fin n)) :
    v.ofLp ⬝ᵥ (M *ᵥ w.ofLp) = ∑ i : Fin n, ∑ j : Fin n, M i j * v i * w j := by
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma dotProduct_ofLp_self_eq_norm_sq {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    v.ofLp ⬝ᵥ v.ofLp = ‖v‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]; exact Finset.sum_congr rfl fun i _ ↦ (sq (v.ofLp i)).symm

private lemma quad_sum_bounds {n : ℕ} {M : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {a₁ a₂ : ℝ} (hM : IsUniformlyBoundedMatrixField M Set.univ a₁ a₂)
    (x v : EuclideanSpace ℝ (Fin n)) :
    a₁ * ‖v‖ ^ 2 ≤ ∑ i : Fin n, ∑ j : Fin n, M x i j * v i * v j ∧
      ∑ i : Fin n, ∑ j : Fin n, M x i j * v i * v j ≤ a₂ * ‖v‖ ^ 2 := by
  rw [← dotProduct_ofLp_self_eq_norm_sq, ← dotProduct_mulVec_ofLp_eq_sum]
  exact ⟨hM.lower (mem_univ x) v.ofLp, hM.upper (mem_univ x) v.ofLp⟩

private lemma derivWithin_lineMap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p q : E) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    derivWithin (fun r : ℝ ↦ p + r • (q - p)) (Icc 0 1) s = q - p :=
  (by simpa using (((hasFDerivAt_id s).smul_const (q - p)).const_add p).hasDerivAt :
    HasDerivAt (fun r : ℝ ↦ p + r • (q - p)) (q - p) s).hasDerivWithinAt.derivWithin
    (uniqueDiffOn_Icc zero_lt_one s hs)

private lemma intervalIntegrable_Icc {E : Type*} [NormedAddCommGroup E] {f : ℝ → E}
    {a b : ℝ} (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) : IntervalIntegrable f volume a b :=
  hf.intervalIntegrable_of_Icc (μ := volume) hab

private lemma ftc_subinterval {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {c : ℝ → E} (hc : ContDiffOn ℝ 1 c (Icc 0 1))
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    ∫ s in a..b, derivWithin c (Icc 0 1) s = c b - c a :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
    (hc.continuousOn.mono (Icc_subset_Icc ha hb))
    (fun s hs ↦ ((hc.differentiableOn one_ne_zero s
      ⟨ha.trans hs.1.le, hs.2.le.trans hb⟩).hasDerivWithinAt).hasDerivAt
      (Icc_mem_nhds (lt_of_le_of_lt ha hs.1) (lt_of_lt_of_le hs.2 hb)))
    (intervalIntegrable_Icc hab
      ((hc.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl).mono
        (Icc_subset_Icc ha hb)))

private lemma continuousOn_quad_form {n : ℕ} {M : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {v : ℝ → EuclideanSpace ℝ (Fin n)} {S : Set ℝ}
    (hM : ∀ i j, ContinuousOn (fun s ↦ M s i j) S) (hv : ContinuousOn v S) :
    ContinuousOn (fun s ↦ (v s).ofLp ⬝ᵥ (M s *ᵥ (v s).ofLp)) S :=
  (continuousOn_finsetSum Finset.univ fun i _ ↦ continuousOn_finsetSum Finset.univ fun j _ ↦
    ((hM i j).mul ((EuclideanSpace.proj i).continuous.comp_continuousOn hv)).mul
      ((EuclideanSpace.proj j).continuous.comp_continuousOn hv)).congr
    fun _ _ ↦ dotProduct_mulVec_ofLp_eq_sum _ _ _

/-- Coordinate Riemannian path energy `∫ s in 0..1, (γ' s)ᵀ M(γ s) (γ' s)`. -/
def matrixPathEnergy {n : ℕ} (M : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (γ : ℝ → EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∫ s in (0 : ℝ)..1,
    (derivWithin γ (Icc 0 1) s).ofLp ⬝ᵥ (M (γ s) *ᵥ (derivWithin γ (Icc 0 1) s).ofLp)

/-- Definitional unfolding of `Dynamics.matrixPathEnergy`. -/
theorem matrixPathEnergy_def {n : ℕ} (M : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (γ : ℝ → EuclideanSpace ℝ (Fin n)) :
    matrixPathEnergy M γ = ∫ s in (0 : ℝ)..1,
      (derivWithin γ (Icc 0 1) s).ofLp ⬝ᵥ (M (γ s) *ᵥ (derivWithin γ (Icc 0 1) s).ofLp) := by
  rw [matrixPathEnergy]

/-- The coordinate path energy of a constant curve on `[0, 1]` vanishes. -/
@[simp] theorem matrixPathEnergy_const {n : ℕ}
    (M : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ) (p : EuclideanSpace ℝ (Fin n)) :
    matrixPathEnergy M (fun _ ↦ p) = 0 := by simp [matrixPathEnergy_def]

/-- When `M x` is positive semidefinite along `γ([0, 1])`, `matrixPathEnergy M γ ≥ 0`. -/
theorem matrixPathEnergy_nonneg {n : ℕ}
    {M : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin n)} (hM : ∀ s ∈ Icc (0 : ℝ) 1, (M (γ s)).PosSemidef) :
    0 ≤ matrixPathEnergy M γ :=
  matrixPathEnergy_def M γ ▸ intervalIntegral.integral_nonneg zero_le_one fun s hs ↦ by
    simpa only [star_trivial] using (hM s hs).dotProduct_mulVec_nonneg _

private lemma mfderivWithin_ofWithMetric_eq {n : ℕ} {m : ℕ∞ω}
    {M : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {hM_smooth : ∀ i j, ContDiff ℝ m (fun x ↦ M x i j)} {hM_pos : ∀ x, (M x).PosDef}
    (c : ℝ → TauCeti.WithMetric (TauCeti.Manifold.matrixRiemannianMetric M hM_smooth hM_pos))
    (s : Set ℝ) (t : ℝ) :
    tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (c t)
      (TauCeti.Manifold.curveVelocityWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) c s t) =
      derivWithin (TauCeti.WithMetric.ofWithMetric ∘ c) s t := by
  let gM := TauCeti.Manifold.matrixRiemannianMetric M hM_smooth hM_pos
  rw [TauCeti.Manifold.curveVelocityWithin_apply]
  have hcomp : writtenInExtChartAt 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) t c =
      TauCeti.WithMetric.ofWithMetric ∘ c := funext fun _ ↦ by simp [writtenInExtChartAt]
  have hset : (extChartAt 𝓘(ℝ, ℝ) t).symm ⁻¹' s ∩ range 𝓘(ℝ, ℝ) = s := by simp [extChartAt]
  by_cases h : MDifferentiableWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) c s t
  · rw [h.mfderivWithin]
    change fderivWithin ℝ (writtenInExtChartAt 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) t c)
      ((extChartAt 𝓘(ℝ, ℝ) t).symm ⁻¹' s ∩ range 𝓘(ℝ, ℝ)) t 1 = _
    rw [hcomp, hset, fderivWithin_derivWithin]
  · have h' : ¬ DifferentiableWithinAt ℝ (TauCeti.WithMetric.ofWithMetric ∘ c) s t :=
        fun hd ↦ h <| by
      rw [mdifferentiableWithinAt_iff]
      refine ⟨by simpa only [Function.comp_def, TauCeti.WithMetric.toWithMetric_ofWithMetric]
        using (TauCeti.WithMetric.continuous_toWithMetric (g := gM)).continuousAt
          |>.comp_continuousWithinAt hd.continuousWithinAt, ?_⟩
      change DifferentiableWithinAt ℝ (writtenInExtChartAt _ _ t c) _ _; rwa [hcomp, hset]
    rw [mfderivWithin_zero_of_not_mdifferentiableWithinAt h,
      derivWithin_zero_of_not_differentiableWithinAt h']; exact map_zero _

/-- For any `C^m` positive-definite matrix field `M` and `C¹` curve `γ` on `[0, 1]`,
`dist (toWithMetric gM (γ 0)) (toWithMetric gM (γ 1)) ^ 2 ≤ matrixPathEnergy M γ`. -/
theorem dist_sq_matrixRiemannianMetric_le_matrixPathEnergy {n : ℕ} {m : ℕ∞ω}
    {M : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    (hM_smooth : ∀ i j, ContDiff ℝ m (fun x ↦ M x i j)) (hM_pos : ∀ x, (M x).PosDef)
    {γ : ℝ → EuclideanSpace ℝ (Fin n)} (hγ : ContDiffOn ℝ 1 γ (Icc 0 1)) :
    let gM := TauCeti.Manifold.matrixRiemannianMetric M hM_smooth hM_pos
    dist (TauCeti.WithMetric.toWithMetric gM (γ 0))
      (TauCeti.WithMetric.toWithMetric gM (γ 1)) ^ 2 ≤ matrixPathEnergy M γ := by
  intro gM; let c : ℝ → TauCeti.WithMetric gM := TauCeti.WithMetric.toWithMetric gM ∘ γ
  have hc : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 1 c (Icc 0 1) :=
    TauCeti.WithMetric.contMDiff_toWithMetric.comp_contMDiffOn (contMDiffOn_iff_contDiffOn.mpr hγ)
  have hed := (TauCeti.IsRiemannianManifold.edist_le_pathELength hc zero_le_one).trans
    (hc.pathELength_le_ofReal_sqrt_energy Subset.rfl)
  have henergy : 2 * (1 - 0) * TauCeti.Manifold.energy 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) c 0 1 =
      matrixPathEnergy M γ := by
    rw [TauCeti.Manifold.energy_eq_integral_curveVelocityWithin c
        (by rw [uIcc_of_le zero_le_one]),
      intervalIntegral.integral_congr (g := fun s ↦ (derivWithin γ (Icc 0 1) s).ofLp ⬝ᵥ
        (M (γ s) *ᵥ (derivWithin γ (Icc 0 1) s).ofLp)) fun s _ ↦ by
        have hcast := mfderivWithin_ofWithMetric_eq (hM_smooth := hM_smooth) (hM_pos := hM_pos)
          c (Icc 0 1) s
        rw [show TauCeti.WithMetric.ofWithMetric ∘ c = γ from funext fun _ ↦ rfl] at hcast
        rw [TauCeti.Manifold.norm_sq_withMetric_matrixRiemannianMetric (c s) _, hcast]
        simpa only [c, Function.comp_def, TauCeti.WithMetric.ofWithMetric_toWithMetric] using
          (dotProduct_mulVec_ofLp_eq_sum (M (γ s)) _ _).symm, ← matrixPathEnergy_def]
    ring
  rw [henergy] at hed
  exact (pow_le_pow_left₀ dist_nonneg (by
    rw [dist_edist]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hed).trans
      (ENNReal.toReal_ofReal (Real.sqrt_nonneg _)).le) 2).trans_eq
    (Real.sq_sqrt (matrixPathEnergy_nonneg fun s _ ↦ (hM_pos (γ s)).posSemidef))

/-- `γ` is a constant-speed energy-minimizing geodesic on `[0, 1]` from `p` to `q` with respect to
matrix field `M`. -/
def IsMinimizingMatrixGeodesic {n : ℕ} (M : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (p q : EuclideanSpace ℝ (Fin n)) (γ : ℝ → EuclideanSpace ℝ (Fin n)) : Prop :=
  ContDiffOn ℝ 2 γ (Icc 0 1) ∧ γ 0 = p ∧ γ 1 = q ∧
    (∀ c : ℝ → EuclideanSpace ℝ (Fin n), ContDiffOn ℝ 1 c (Icc 0 1) → c 0 = p → c 1 = q →
      matrixPathEnergy M γ ≤ matrixPathEnergy M c) ∧
    ∀ s ∈ Icc (0 : ℝ) 1,
      (derivWithin γ (Icc 0 1) s).ofLp ⬝ᵥ (M (γ s) *ᵥ (derivWithin γ (Icc 0 1) s).ofLp) =
        matrixPathEnergy M γ

/-- Definitional unfolding of `Dynamics.IsMinimizingMatrixGeodesic`. -/
theorem isMinimizingMatrixGeodesic_def {n : ℕ}
    (M : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (p q : EuclideanSpace ℝ (Fin n)) (γ : ℝ → EuclideanSpace ℝ (Fin n)) :
    IsMinimizingMatrixGeodesic M p q γ = (ContDiffOn ℝ 2 γ (Icc 0 1) ∧ γ 0 = p ∧ γ 1 = q ∧
      (∀ c : ℝ → EuclideanSpace ℝ (Fin n), ContDiffOn ℝ 1 c (Icc 0 1) → c 0 = p → c 1 = q →
        matrixPathEnergy M γ ≤ matrixPathEnergy M c) ∧
      ∀ s ∈ Icc (0 : ℝ) 1,
        (derivWithin γ (Icc 0 1) s).ofLp ⬝ᵥ (M (γ s) *ᵥ (derivWithin γ (Icc 0 1) s).ofLp) =
          matrixPathEnergy M γ) := by rw [IsMinimizingMatrixGeodesic]

/-- Characterization of `Dynamics.IsMinimizingMatrixGeodesic`. -/
@[simp, grind =] theorem isMinimizingMatrixGeodesic_iff {n : ℕ}
    {M : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {p q : EuclideanSpace ℝ (Fin n)} {γ : ℝ → EuclideanSpace ℝ (Fin n)} :
    IsMinimizingMatrixGeodesic M p q γ ↔ ContDiffOn ℝ 2 γ (Icc 0 1) ∧ γ 0 = p ∧ γ 1 = q ∧
      (∀ c : ℝ → EuclideanSpace ℝ (Fin n), ContDiffOn ℝ 1 c (Icc 0 1) → c 0 = p → c 1 = q →
        matrixPathEnergy M γ ≤ matrixPathEnergy M c) ∧
      ∀ s ∈ Icc (0 : ℝ) 1,
        (derivWithin γ (Icc 0 1) s).ofLp ⬝ᵥ (M (γ s) *ᵥ (derivWithin γ (Icc 0 1) s).ofLp) =
          matrixPathEnergy M γ := by rw [isMinimizingMatrixGeodesic_def]

/-- **Hopf–Rinow Existence of Minimizing Matrix Geodesics**: for any smooth (`C^∞`) uniformly
bounded matrix field `M` on `EuclideanSpace ℝ (Fin n)` with `0 < a₁ ≤ a₂` and any `p, q`, there
exists a constant-speed minimizing geodesic `γ` from `p` to `q` whose path energy equals the
squared Riemannian distance and obeys `a₁ ‖q - p‖² ≤ E ≤ a₂ ‖q - p‖²`. -/
theorem exists_isMinimizingMatrixGeodesic {n : ℕ}
    {M : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ} {a₁ a₂ : ℝ}
    (hM_smooth : ∀ i j, ContDiff ℝ ∞ (fun x ↦ M x i j))
    (hM_bdd : IsUniformlyBoundedMatrixField M Set.univ a₁ a₂) (p q : EuclideanSpace ℝ (Fin n)) :
    let gM := TauCeti.Manifold.matrixRiemannianMetric M hM_smooth
      (fun x ↦ hM_bdd.posDef (mem_univ x))
    ∃ γ : ℝ → EuclideanSpace ℝ (Fin n),
      IsMinimizingMatrixGeodesic M p q γ ∧
      matrixPathEnergy M γ = dist (TauCeti.WithMetric.toWithMetric gM p)
        (TauCeti.WithMetric.toWithMetric gM q) ^ 2 ∧
      a₁ * ‖q - p‖ ^ 2 ≤ matrixPathEnergy M γ ∧ matrixPathEnergy M γ ≤ a₂ * ‖q - p‖ ^ 2 := by
  intro gM; have h_pos : ∀ x, (M x).PosDef := fun x ↦ hM_bdd.posDef (mem_univ x)
  let p' := TauCeti.WithMetric.toWithMetric gM p; let q' := TauCeti.WithMetric.toWithMetric gM q
  have h_low := fun x v ↦ (quad_sum_bounds hM_bdd x v).1
  obtain ⟨v, hvq, hv_norm⟩ := TauCeti.Manifold.exists_riemannianExp_eq_and_norm_eq_dist
    (TauCeti.Manifold.expDomain_withMetric_matrixRiemannianMetric_eq_univ hM_bdd.a₁_pos h_low p')
    q'
  have hJ := TauCeti.Manifold.geodesicInterval_withMetric_matrixRiemannianMetric_eq_univ
    hM_bdd.a₁_pos h_low p' v
  let γM := TauCeti.Manifold.maximalGeodesic 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
    (TauCeti.WithMetric gM) p' v
  let γ := TauCeti.WithMetric.ofWithMetric ∘ γM
  have hgeo_univ : TauCeti.Manifold.IsGeodesicCurveOn 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) γM univ :=
    hJ ▸ (TauCeti.Manifold.isGeodesicCurveOnFrom_maximalGeodesic p' v).isGeodesicCurveOn
  have hspeed : ∀ s ∈ Icc (0 : ℝ) 1,
      (derivWithin γ (Icc 0 1) s).ofLp ⬝ᵥ (M (γ s) *ᵥ (derivWithin γ (Icc 0 1) s).ofLp) =
        dist p' q' ^ 2 := fun s hs ↦ by
    have hvel_eq : TauCeti.Manifold.curveVelocityWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) γM
        (Icc 0 1) s = TauCeti.Manifold.curveVelocity 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) γM s := by
      rw [← TauCeti.Manifold.curveVelocityWithin_univ]
      exact TauCeti.Manifold.curveVelocityWithin_subset (subset_univ _)
        (uniqueDiffOn_Icc zero_lt_one s hs) (hgeo_univ.mdifferentiableOn s (mem_univ s))
    have hns := TauCeti.Manifold.norm_sq_withMetric_matrixRiemannianMetric (γM s)
      (TauCeti.Manifold.curveVelocity 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) γM s)
    rw [← real_inner_self_eq_norm_sq,
      TauCeti.Manifold.inner_curveVelocity_maximalGeodesic_self (hJ ▸ mem_univ s),
      real_inner_self_eq_norm_sq, hv_norm, ← hvel_eq] at hns
    change _ = ∑ i : Fin n, ∑ j : Fin n,
      M (γ s) i j * (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (γM s) _) i *
        (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (γM s) _) j at hns
    rw [mfderivWithin_ofWithMetric_eq (hM_smooth := hM_smooth) (hM_pos := h_pos)
      γM (Icc 0 1) s] at hns
    simpa only [dotProduct_mulVec_ofLp_eq_sum] using hns.symm
  have hE_eq : matrixPathEnergy M γ = dist p' q' ^ 2 := by
    rw [matrixPathEnergy_def, intervalIntegral.integral_congr (g := fun _ ↦ dist p' q' ^ 2)
      fun s hs ↦ hspeed s (by rwa [uIcc_of_le zero_le_one] at hs)]; simp
  have hge := TauCeti.Manifold.dist_matrixRiemannianMetric_ge (hg_smooth := hM_smooth)
    (hg_pos := h_pos) hM_bdd.a₁_pos.le h_low p q
  have hle := TauCeti.Manifold.dist_matrixRiemannianMetric_le (hg_smooth := hM_smooth)
    (hg_pos := h_pos) hM_bdd.a₂_pos.le (fun x v ↦ (quad_sum_bounds hM_bdd x v).2) p q
  refine ⟨γ, ⟨contMDiffOn_iff_contDiffOn.mp <|
      TauCeti.WithMetric.contMDiff_ofWithMetric.comp_contMDiffOn
        (hgeo_univ.contMDiffOn.mono (subset_univ _)),
    by simp [γ, γM, p', TauCeti.Manifold.maximalGeodesic_zero],
    by have h1 : γM 1 = q' := by dsimp only [γM]; rw [← TauCeti.Manifold.riemannianExp_def, hvq]
       simp [γ, h1, q'],
    fun c hc hc0 hc1 ↦ hE_eq ▸ by
      simpa only [p', q', hc0, hc1] using
        dist_sq_matrixRiemannianMetric_le_matrixPathEnergy hM_smooth h_pos hc,
    fun s hs ↦ (hspeed s hs).trans hE_eq.symm⟩, hE_eq,
    by rw [hE_eq, norm_sub_rev]
       exact (by rw [mul_pow, Real.sq_sqrt hM_bdd.a₁_pos.le] : a₁ * ‖p - q‖ ^ 2 =
         (Real.sqrt a₁ * ‖p - q‖) ^ 2) ▸ pow_le_pow_left₀ (by positivity) hge 2,
    by rw [hE_eq, norm_sub_rev]
       exact (pow_le_pow_left₀ dist_nonneg hle 2).trans_eq
         (by rw [mul_pow, Real.sq_sqrt hM_bdd.a₂_pos.le])⟩

private lemma const_matrix_energy_le {n : ℕ} {M₀ : Matrix (Fin n) (Fin n) ℝ} (hM₀ : M₀.PosDef)
    {p q : EuclideanSpace ℝ (Fin n)} {c : ℝ → EuclideanSpace ℝ (Fin n)}
    (hc : ContDiffOn ℝ 1 c (Icc 0 1)) (hc0 : c 0 = p) (hc1 : c 1 = q) :
    (q - p).ofLp ⬝ᵥ (M₀ *ᵥ (q - p).ofLp) ≤ matrixPathEnergy (fun _ ↦ M₀) c := by
  rw [matrixPathEnergy_def]; let w := q - p; have hsym : M₀ᵀ = M₀ := hM₀.isHermitian.eq
  have hc_cont := hc.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl
  let L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := ∑ i : Fin n, (M₀ *ᵥ w.ofLp) i • EuclideanSpace.proj i
  have hL : ∀ z, L z = (M₀ *ᵥ w.ofLp) ⬝ᵥ z.ofLp := fun z ↦ by simp [L, dotProduct]
  have hlin_int : ∫ s in (0 : ℝ)..1, L (derivWithin c (Icc 0 1) s) = L w := by
    have hftc := ftc_subinterval hc le_rfl zero_le_one le_rfl; rw [hc1, hc0] at hftc
    simpa only [Function.comp_def, hftc] using
      L.intervalIntegral_comp_comm (intervalIntegrable_Icc zero_le_one hc_cont)
  have hintL :=
    intervalIntegrable_Icc zero_le_one ((L.continuous.comp_continuousOn hc_cont).const_mul 2)
  have hint2 := intervalIntegrable_Icc zero_le_one
    (continuousOn_quad_form (M := fun _ ↦ M₀) (fun _ _ ↦ continuousOn_const (c := _)) hc_cont)
  have hmono := intervalIntegral.integral_mono_on zero_le_one
    (hintL.sub (intervalIntegrable_const (c := w.ofLp ⬝ᵥ (M₀ *ᵥ w.ofLp)))) hint2 fun s _ ↦ by
      have hnn := hM₀.posSemidef.dotProduct_mulVec_nonneg (derivWithin c (Icc 0 1) s - w).ofLp
      simp only [star_trivial, WithLp.ofLp_sub, Matrix.mulVec_sub,
        dotProduct_sub, sub_dotProduct] at hnn
      have h1 : (derivWithin c (Icc 0 1) s).ofLp ⬝ᵥ (M₀ *ᵥ w.ofLp) =
          L (derivWithin c (Icc 0 1) s) := (dotProduct_comm _ _).trans (hL _).symm
      have h2 : w.ofLp ⬝ᵥ (M₀ *ᵥ (derivWithin c (Icc 0 1) s).ofLp) =
          L (derivWithin c (Icc 0 1) s) := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsym, ← hL]
      change 2 * L (derivWithin c (Icc 0 1) s) - w.ofLp ⬝ᵥ (M₀ *ᵥ w.ofLp) ≤ _; linarith
  rw [intervalIntegral.integral_sub hintL intervalIntegrable_const,
    intervalIntegral.integral_const_mul,
    show (∫ x in (0 : ℝ)..1, (⇑L ∘ derivWithin c (Icc 0 1)) x) =
      ∫ s in (0 : ℝ)..1, L (derivWithin c (Icc 0 1) s) from rfl,
    hlin_int, hL, dotProduct_comm, intervalIntegral.integral_const] at hmono
  simp only [sub_zero, one_smul] at hmono; linarith

/-- **Constant-Metric Straight-Line Geodesic Theorem**: for any constant positive-definite matrix
`M₀`, `s ↦ p + s • (q - p)` is a constant-speed minimizing geodesic with energy
`(q - p)ᵀ M₀ (q - p)`. -/
theorem isMinimizingMatrixGeodesic_lineMap_of_const {n : ℕ}
    {M₀ : Matrix (Fin n) (Fin n) ℝ} (hM₀ : M₀.PosDef) (p q : EuclideanSpace ℝ (Fin n)) :
    IsMinimizingMatrixGeodesic (fun _ ↦ M₀) p q (fun s ↦ p + s • (q - p)) ∧
      matrixPathEnergy (fun _ ↦ M₀) (fun s ↦ p + s • (q - p)) =
        (q - p).ofLp ⬝ᵥ (M₀ *ᵥ (q - p).ofLp) := by
  let γ : ℝ → EuclideanSpace ℝ (Fin n) := fun s ↦ p + s • (q - p)
  have hE : matrixPathEnergy (fun _ ↦ M₀) γ = (q - p).ofLp ⬝ᵥ (M₀ *ᵥ (q - p).ofLp) := by
    rw [matrixPathEnergy_def, intervalIntegral.integral_congr
      (g := fun _ ↦ (q - p).ofLp ⬝ᵥ (M₀ *ᵥ (q - p).ofLp))
      fun s hs ↦ by rw [derivWithin_lineMap p q (by rwa [uIcc_of_le zero_le_one] at hs)]]; simp
  refine ⟨⟨(contDiff_const.add (contDiff_id.smul contDiff_const)).contDiffOn,
    by simp, by simp, fun c hc hc0 hc1 ↦ hE.symm ▸ const_matrix_energy_le hM₀ hc hc0 hc1,
    fun s hs ↦ by rw [derivWithin_lineMap p q hs, hE]⟩, hE⟩

/-- Variational minimum geodesic energy between `p` and `q` under matrix field `M`. -/
def minGeodesicEnergy {n : ℕ} (M : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (p q : EuclideanSpace ℝ (Fin n)) : ℝ :=
  sInf (matrixPathEnergy M '' {c : ℝ → EuclideanSpace ℝ (Fin n) |
    ContDiffOn ℝ 1 c (Icc 0 1) ∧ c 0 = p ∧ c 1 = q})

/-- Definitional unfolding of `Dynamics.minGeodesicEnergy`. -/
theorem minGeodesicEnergy_def {n : ℕ} (M : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (p q : EuclideanSpace ℝ (Fin n)) :
    minGeodesicEnergy M p q = sInf (matrixPathEnergy M '' {c : ℝ → EuclideanSpace ℝ (Fin n) |
      ContDiffOn ℝ 1 c (Icc 0 1) ∧ c 0 = p ∧ c 1 = q}) := by rw [minGeodesicEnergy]

/-- Any `C¹` curve `c` on `[0, 1]` joining `p` to `q` upper-bounds `minGeodesicEnergy M p q` when
`M` is pointwise positive semidefinite. -/
theorem minGeodesicEnergy_le_matrixPathEnergy {n : ℕ}
    {M : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    (hM : ∀ x, (M x).PosSemidef) {p q : EuclideanSpace ℝ (Fin n)}
    {c : ℝ → EuclideanSpace ℝ (Fin n)} (hc : ContDiffOn ℝ 1 c (Icc 0 1)) (hc0 : c 0 = p)
    (hc1 : c 1 = q) : minGeodesicEnergy M p q ≤ matrixPathEnergy M c :=
  csInf_le ⟨0, by rintro _ ⟨c, _, rfl⟩; exact matrixPathEnergy_nonneg fun s _ ↦ hM (c s)⟩
    ⟨c, ⟨hc, hc0, hc1⟩, rfl⟩

/-- When `M` is pointwise positive semidefinite, `0 ≤ minGeodesicEnergy M p q`. -/
theorem minGeodesicEnergy_nonneg {n : ℕ}
    {M : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    (hM : ∀ x, (M x).PosSemidef) (p q : EuclideanSpace ℝ (Fin n)) :
    0 ≤ minGeodesicEnergy M p q :=
  le_csInf ⟨_, fun s ↦ p + s • (q - p),
    ⟨(contDiff_const.add (contDiff_id.smul contDiff_const)).contDiffOn, by simp, by simp⟩, rfl⟩
    (by rintro _ ⟨c, _, rfl⟩; exact matrixPathEnergy_nonneg fun _ _ ↦ hM _)

/-- On the diagonal `p = q`, `minGeodesicEnergy M p p = 0` when `M` is positive semidefinite. -/
@[simp] theorem minGeodesicEnergy_self {n : ℕ}
    {M : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    (hM : ∀ x, (M x).PosSemidef) (p : EuclideanSpace ℝ (Fin n)) :
    minGeodesicEnergy M p p = 0 :=
  le_antisymm
    (by simpa using minGeodesicEnergy_le_matrixPathEnergy hM (contDiffOn_const (c := p)) rfl rfl)
    (minGeodesicEnergy_nonneg hM p p)

/-- Along any `IsMinimizingMatrixGeodesic M p q γ`, `minGeodesicEnergy M p q` equals
`matrixPathEnergy M γ`. -/
theorem IsMinimizingMatrixGeodesic.minGeodesicEnergy_eq {n : ℕ}
    {M : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {p q : EuclideanSpace ℝ (Fin n)} {γ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hγ : IsMinimizingMatrixGeodesic M p q γ) :
    minGeodesicEnergy M p q = matrixPathEnergy M γ := by
  obtain ⟨hγ2, hγ0, hγ1, hmin, _⟩ := isMinimizingMatrixGeodesic_iff.mp hγ
  exact IsLeast.csInf_eq ⟨⟨γ, ⟨hγ2.of_le one_le_two, hγ0, hγ1⟩, rfl⟩,
    by rintro _ ⟨c, ⟨hc, hc0, hc1⟩, rfl⟩; exact hmin c hc hc0 hc1⟩

/-- For a constant positive-definite matrix `M₀`, `minGeodesicEnergy (fun _ ↦ M₀) p q` equals
`(q - p)ᵀ M₀ (q - p)`. -/
theorem minGeodesicEnergy_const_posDef {n : ℕ} {M₀ : Matrix (Fin n) (Fin n) ℝ} (hM₀ : M₀.PosDef)
    (p q : EuclideanSpace ℝ (Fin n)) :
    minGeodesicEnergy (fun _ ↦ M₀) p q = (q - p).ofLp ⬝ᵥ (M₀ *ᵥ (q - p).ofLp) :=
  let ⟨hgeo, hE⟩ := isMinimizingMatrixGeodesic_lineMap_of_const hM₀ p q
  hgeo.minGeodesicEnergy_eq.trans hE

/-- For a smooth (`C^∞`) uniformly bounded matrix field `M`, `minGeodesicEnergy M p q` equals the
squared Riemannian distance on `WithMetric (matrixRiemannianMetric ...)`. -/
theorem minGeodesicEnergy_eq_dist_sq {n : ℕ}
    {M : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ} {a₁ a₂ : ℝ}
    (hM_smooth : ∀ i j, ContDiff ℝ ∞ (fun x ↦ M x i j))
    (hM_bdd : IsUniformlyBoundedMatrixField M Set.univ a₁ a₂) (p q : EuclideanSpace ℝ (Fin n)) :
    let gM := TauCeti.Manifold.matrixRiemannianMetric M hM_smooth
      (fun x ↦ hM_bdd.posDef (mem_univ x))
    minGeodesicEnergy M p q =
      dist (TauCeti.WithMetric.toWithMetric gM p) (TauCeti.WithMetric.toWithMetric gM q) ^ 2 := by
  intro gM; obtain ⟨_, hgeo, hE, _, _⟩ := exists_isMinimizingMatrixGeodesic hM_smooth hM_bdd p q
  exact hgeo.minGeodesicEnergy_eq.trans hE

/-- Uniform spectral sandwich `a₁ ‖q - p‖² ≤ minGeodesicEnergy M p q ≤ a₂ ‖q - p‖²` for a smooth
uniformly bounded matrix field `M`. -/
theorem minGeodesicEnergy_bounds {n : ℕ}
    {M : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ} {a₁ a₂ : ℝ}
    (hM_smooth : ∀ i j, ContDiff ℝ ∞ (fun x ↦ M x i j))
    (hM_bdd : IsUniformlyBoundedMatrixField M Set.univ a₁ a₂) (p q : EuclideanSpace ℝ (Fin n)) :
    a₁ * ‖q - p‖ ^ 2 ≤ minGeodesicEnergy M p q ∧
      minGeodesicEnergy M p q ≤ a₂ * ‖q - p‖ ^ 2 := by
  obtain ⟨_, hgeo, _, hlo, hhi⟩ := exists_isMinimizingMatrixGeodesic hM_smooth hM_bdd p q
  exact hgeo.minGeodesicEnergy_eq ▸ ⟨hlo, hhi⟩

end Dynamics

end
