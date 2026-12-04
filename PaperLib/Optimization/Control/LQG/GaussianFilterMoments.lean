module

public import PaperLib.Optimization.Control.LQG.GaussianShockModel

import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence

/-!
# Noise-Only Stationary Kalman Filter Moments and Independence

Proves stationary zero-mean, exact covariance, and statistical independence properties for the
noise-only Kalman estimation error `Optimization.noiseOnlyError` and innovation sequence
`Optimization.noiseOnlyInnov` relative to the observation prefix
`Optimization.noiseOnlyOutputPrefix` and auxiliary randomization `aux` under
`Optimization.IsGaussianLQGShocks`.

## Main declarations

- `Optimization.memLp_noiseOnlyError_of_gaussian`,
  `Optimization.memLp_noiseOnlyInnov_of_gaussian`,
  `Optimization.vecMean_noiseOnlyError`, `Optimization.vecCov_noiseOnlyError`,
  `Optimization.noiseOnlyError_indepFun_noiseOnlyOutputPrefix`,
  `Optimization.noiseOnlyError_indepFun_aux_noiseOnlyOutputPrefix`,
  `Optimization.vecMean_noiseOnlyInnov`, `Optimization.vecCov_noiseOnlyInnov`,
  `Optimization.noiseOnlyInnov_indepFun_aux_noiseOnlyOutputPrefix`.
-/

public section

open scoped Matrix RealInnerProductSpace
open MeasureTheory ProbabilityTheory WithLp

namespace Optimization

section PredErrAlgebra

variable {nx ny : Type*} [Fintype nx]

private def noiseOnlyPredErr [Fintype ny] (A : Matrix nx nx ℝ) (C : Matrix ny nx ℝ)
    (F : Matrix nx ny ℝ) (x₀ : nx → ℝ) (w : ℕ → nx → ℝ) (v : ℕ → ny → ℝ) : ℕ → nx → ℝ
  | 0 => x₀
  | t + 1 => A *ᵥ noiseOnlyError A C F x₀ w v t + w t

private lemma noiseOnlyPredErr_succ_eq_state_sub [Fintype ny] (A : Matrix nx nx ℝ)
    (C : Matrix ny nx ℝ) (F : Matrix nx ny ℝ) (x₀ : nx → ℝ) (w : ℕ → nx → ℝ)
    (v : ℕ → ny → ℝ) (t : ℕ) :
    noiseOnlyPredErr A C F x₀ w v (t + 1) =
      noiseOnlyState A x₀ w (t + 1) - A *ᵥ noiseOnlyFilteredState A C F x₀ w v t := by
  simp only [noiseOnlyPredErr, noiseOnlyError_apply, noiseOnlyState_succ, Matrix.mulVec_sub]; abel

private lemma noiseOnlyError_zero_eq [DecidableEq nx] [Fintype ny] (A : Matrix nx nx ℝ)
    (C : Matrix ny nx ℝ) (F : Matrix nx ny ℝ) (x₀ : nx → ℝ) (w : ℕ → nx → ℝ)
    (v : ℕ → ny → ℝ) :
    noiseOnlyError A C F x₀ w v 0 =
      ((1 : Matrix nx nx ℝ) - F * C) *ᵥ noiseOnlyPredErr A C F x₀ w v 0 - F *ᵥ v 0 := by
  simp only [noiseOnlyError_apply, noiseOnlyState_zero, noiseOnlyFilteredState_zero,
    noiseOnlyOutput_apply, noiseOnlyPredErr, Matrix.mulVec_add, Matrix.sub_mulVec,
    Matrix.one_mulVec, Matrix.mulVec_mulVec]; abel

private lemma noiseOnlyError_succ_eq [DecidableEq nx] [Fintype ny] (A : Matrix nx nx ℝ)
    (C : Matrix ny nx ℝ) (F : Matrix nx ny ℝ) (x₀ : nx → ℝ) (w : ℕ → nx → ℝ)
    (v : ℕ → ny → ℝ) (t : ℕ) :
    noiseOnlyError A C F x₀ w v (t + 1) =
      ((1 : Matrix nx nx ℝ) - F * C) *ᵥ noiseOnlyPredErr A C F x₀ w v (t + 1) - F *ᵥ v (t + 1) := by
  have hst : noiseOnlyState A x₀ w (t + 1) =
      noiseOnlyPredErr A C F x₀ w v (t + 1) + A *ᵥ noiseOnlyFilteredState A C F x₀ w v t := by
    rw [noiseOnlyPredErr_succ_eq_state_sub]; abel
  have hdiff :
      C *ᵥ (noiseOnlyPredErr A C F x₀ w v (t + 1) +
        A *ᵥ noiseOnlyFilteredState A C F x₀ w v t) + v (t + 1) -
        C *ᵥ (A *ᵥ noiseOnlyFilteredState A C F x₀ w v t) =
      C *ᵥ noiseOnlyPredErr A C F x₀ w v (t + 1) + v (t + 1) := by
    rw [Matrix.mulVec_add]; abel
  rw [noiseOnlyError_apply, noiseOnlyFilteredState_succ, noiseOnlyOutput_apply, hst]
  dsimp only
  rw [hdiff, Matrix.mulVec_add, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_mulVec]
  abel

private lemma noiseOnlyInnov_eq_predErr [Fintype ny] (A : Matrix nx nx ℝ) (C : Matrix ny nx ℝ)
    (F : Matrix nx ny ℝ) (x₀ : nx → ℝ) (w : ℕ → nx → ℝ) (v : ℕ → ny → ℝ) (t : ℕ) :
    noiseOnlyInnov A C F x₀ w v t =
      F *ᵥ (C *ᵥ noiseOnlyPredErr A C F x₀ w v (t + 1) + v (t + 1)) := by
  have hst : noiseOnlyState A x₀ w (t + 1) =
      noiseOnlyPredErr A C F x₀ w v (t + 1) + A *ᵥ noiseOnlyFilteredState A C F x₀ w v t := by
    rw [noiseOnlyPredErr_succ_eq_state_sub]; abel
  have hdiff :
      C *ᵥ (noiseOnlyPredErr A C F x₀ w v (t + 1) +
        A *ᵥ noiseOnlyFilteredState A C F x₀ w v t) + v (t + 1) -
        C *ᵥ (A *ᵥ noiseOnlyFilteredState A C F x₀ w v t) =
      C *ᵥ noiseOnlyPredErr A C F x₀ w v (t + 1) + v (t + 1) := by
    rw [Matrix.mulVec_add]; abel
  rw [noiseOnlyInnov_apply, noiseOnlyOutput_apply, hst, hdiff]

private lemma noiseOnlyOutput_succ_eq_predErr [Fintype ny] (A : Matrix nx nx ℝ) (C : Matrix ny nx ℝ)
    (F : Matrix nx ny ℝ) (x₀ : nx → ℝ) (w : ℕ → nx → ℝ) (v : ℕ → ny → ℝ) (t : ℕ) :
    noiseOnlyOutput A C x₀ w v (t + 1) =
      C *ᵥ (A *ᵥ noiseOnlyFilteredState A C F x₀ w v t) +
        (C *ᵥ noiseOnlyPredErr A C F x₀ w v (t + 1) + v (t + 1)) := by
  have hst : noiseOnlyState A x₀ w (t + 1) =
      noiseOnlyPredErr A C F x₀ w v (t + 1) + A *ᵥ noiseOnlyFilteredState A C F x₀ w v t := by
    rw [noiseOnlyPredErr_succ_eq_state_sub]; abel
  rw [noiseOnlyOutput_apply, hst, Matrix.mulVec_add]; abel

end PredErrAlgebra

section PredErrAndProjection

private noncomputable def shockTuple {nx ny Ω : Type*}
    (x₀ : Ω → nx → ℝ) (w : ℕ → Ω → nx → ℝ) (v : ℕ → Ω → ny → ℝ) (N : ℕ) (ω : Ω) :
    (EuclideanSpace ℝ nx × (Fin N → EuclideanSpace ℝ nx)) × (Fin (N + 1) → EuclideanSpace ℝ ny) :=
  ((toLp 2 (x₀ ω), fun s : Fin N ↦ toLp 2 (w s.1 ω)),
    fun s : Fin (N + 1) ↦ toLp 2 (v s.1 ω))

private lemma hasGaussianLaw_shockTuple {nx ny Ω Ωaux : Type*}
    [Fintype nx] [Fintype ny] [DecidableEq nx] [DecidableEq ny]
    [MeasurableSpace Ω] [MeasurableSpace Ωaux]
    {μ : Measure Ω} {S SigmaW : Matrix nx nx ℝ} {SigmaV : Matrix ny ny ℝ}
    {aux : Ω → Ωaux} {x₀ : Ω → nx → ℝ} {w : ℕ → Ω → nx → ℝ} {v : ℕ → Ω → ny → ℝ}
    (hshocks : IsGaussianLQGShocks μ S SigmaW SigmaV aux x₀ w v) (N : ℕ) :
    HasGaussianLaw (shockTuple x₀ w v N) μ := by
  let Xxw : Option (Fin N) → Ω → EuclideanSpace ℝ nx
    | none => fun ω ↦ toLp 2 (x₀ ω)
    | some s => fun ω ↦ toLp 2 (w s.1 ω)
  have hXxw_gauss : ∀ o, HasGaussianLaw (Xxw o) μ := by
    rintro (_ | s)
    · exact hshocks.hasLaw_x₀.hasGaussianLaw
    · exact (hshocks.hasLaw_w s.1).hasGaussianLaw
  have hXxw_ind : iIndepFun Xxw μ := by
    have hg_inj : Function.Injective (Option.map Fin.val : Option (Fin N) → Option ℕ) := by
      rintro (_ | a) (_ | b) h
      · rfl
      · cases h
      · cases h
      · exact congrArg some (Fin.ext (Option.some.inj h))
    have hpre := (hshocks.indep_x₀_w.precomp hg_inj).comp
      (fun _ (x : nx → ℝ) ↦ toLp 2 x)
      fun _ ↦ (PiLp.continuous_toLp 2 (fun _ : nx ↦ ℝ)).measurable
    convert hpre using 1; funext o ω; rcases o with _ | s <;> rfl
  let L_xw : (Option (Fin N) → EuclideanSpace ℝ nx) ≃L[ℝ]
      EuclideanSpace ℝ nx × (Fin N → EuclideanSpace ℝ nx) :=
    { toFun := fun f ↦ (f none, fun s ↦ f (some s))
      invFun := fun p o ↦ Option.elim o p.1 p.2
      left_inv := fun f ↦ by funext o; rcases o with _ | s <;> rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      continuous_toFun :=
        (continuous_apply none).prodMk (continuous_pi fun s ↦ continuous_apply (some s))
      continuous_invFun := continuous_pi fun o ↦ by
        rcases o with _ | s
        · exact continuous_fst
        · exact (continuous_apply s).comp continuous_snd }
  have hx₀w_g : HasGaussianLaw (fun ω ↦ (toLp 2 (x₀ ω), fun s : Fin N ↦ toLp 2 (w s.1 ω))) μ :=
    (hXxw_ind.hasGaussianLaw hXxw_gauss).map_equiv L_xw
  let Xv : Fin (N + 1) → Ω → EuclideanSpace ℝ ny := fun s ω ↦ toLp 2 (v s.1 ω)
  have hXv_ind : iIndepFun Xv μ :=
    (hshocks.indep_v.precomp (Fin.val_injective (n := N + 1))).comp
      (fun _ (y : ny → ℝ) ↦ toLp 2 y)
      fun _ ↦ (PiLp.continuous_toLp 2 (fun _ : ny ↦ ℝ)).measurable
  have hv_g : HasGaussianLaw (fun ω s ↦ Xv s ω) μ :=
    hXv_ind.hasGaussianLaw fun s ↦ (hshocks.hasLaw_v s.1).hasGaussianLaw
  let φ₁ : (nx → ℝ) × (ℕ → nx → ℝ) →
      EuclideanSpace ℝ nx × (Fin N → EuclideanSpace ℝ nx) :=
    fun p ↦ (toLp 2 p.1, fun s : Fin N ↦ toLp 2 (p.2 s.1))
  let φ₂ : (ℕ → ny → ℝ) → (Fin (N + 1) → EuclideanSpace ℝ ny) :=
    fun q s ↦ toLp 2 (q s.1)
  have hφ₁ : Measurable φ₁ :=
    ((PiLp.continuous_toLp 2 (fun _ : nx ↦ ℝ)).measurable.comp measurable_fst).prodMk
      (measurable_pi_iff.mpr fun s ↦
        (PiLp.continuous_toLp 2 (fun _ : nx ↦ ℝ)).measurable.comp
          ((measurable_pi_apply s.1).comp measurable_snd))
  have hφ₂ : Measurable φ₂ := measurable_pi_iff.mpr fun s ↦
    (PiLp.continuous_toLp 2 (fun _ : ny ↦ ℝ)).measurable.comp (measurable_pi_apply s.1)
  exact (hshocks.indep_x₀w_v.comp hφ₁ hφ₂).hasGaussianLaw hx₀w_g hv_g

private def truncSeq {α : Type*} [Zero α] {N : ℕ} (f : Fin N → α) (s : ℕ) : α :=
  if hs : s < N then f ⟨s, hs⟩ else 0

private lemma truncSeq_add {α : Type*} [AddCommMonoid α] {N : ℕ} (f g : Fin N → α) :
    truncSeq (f + g) = truncSeq f + truncSeq g := by
  funext s; by_cases hs : s < N <;> simp [truncSeq, hs]

private lemma truncSeq_smul {α : Type*} [AddCommMonoid α] [Module ℝ α] {N : ℕ}
    (c : ℝ) (f : Fin N → α) : truncSeq (c • f) = c • truncSeq f := by
  funext s; by_cases hs : s < N <;> simp [truncSeq, hs]

private lemma truncSeq_eq_of_lt {α : Type*} [Zero α] {N : ℕ} (f : ℕ → α) {s : ℕ} (hs : s < N) :
    truncSeq (fun i : Fin N ↦ f i.1) s = f s := by
  simp [truncSeq, hs]

private lemma hasGaussianLaw_shockLinear {nx ny Ω Ωaux β : Type*}
    [Fintype nx] [Fintype ny] [DecidableEq nx] [DecidableEq ny]
    [MeasurableSpace Ω] [MeasurableSpace Ωaux]
    [NormedAddCommGroup β] [NormedSpace ℝ β] [MeasurableSpace β] [BorelSpace β]
    {μ : Measure Ω} {S SigmaW : Matrix nx nx ℝ} {SigmaV : Matrix ny ny ℝ}
    {aux : Ω → Ωaux} {x₀ : Ω → nx → ℝ} {w : ℕ → Ω → nx → ℝ} {v : ℕ → Ω → ny → ℝ}
    (hshocks : IsGaussianLQGShocks μ S SigmaW SigmaV aux x₀ w v) (N : ℕ)
    (G : (nx → ℝ) → (ℕ → nx → ℝ) → (ℕ → ny → ℝ) → β)
    (hadd : ∀ x₁ x₂ w₁ w₂ v₁ v₂, G (x₁ + x₂) (w₁ + w₂) (v₁ + v₂) = G x₁ w₁ v₁ + G x₂ w₂ v₂)
    (hsmul : ∀ (c : ℝ) x₀ w v, G (c • x₀) (c • w) (c • v) = c • G x₀ w v)
    (hcongr : ∀ x₀ w₁ w₂ v₁ v₂,
      (∀ s < N, w₁ s = w₂ s) → (∀ s ≤ N, v₁ s = v₂ s) → G x₀ w₁ v₁ = G x₀ w₂ v₂) :
    HasGaussianLaw (fun ω ↦ G (x₀ ω) (fun s ↦ w s ω) (fun s ↦ v s ω)) μ := by
  let Dom :=
    (EuclideanSpace ℝ nx × (Fin N → EuclideanSpace ℝ nx)) × (Fin (N + 1) → EuclideanSpace ℝ ny)
  let Φ : Dom →ₗ[ℝ] β :=
    { toFun := fun q ↦
        G (q.1.1).ofLp (truncSeq fun s : Fin N ↦ (q.1.2 s).ofLp)
          (truncSeq fun s : Fin (N + 1) ↦ (q.2 s).ofLp)
      map_add' := fun q₁ q₂ ↦ by
        have hx : (q₁ + q₂).1.1.ofLp = q₁.1.1.ofLp + q₂.1.1.ofLp := rfl
        have hw : (fun s : Fin N ↦ ((q₁ + q₂).1.2 s).ofLp) =
            (fun s ↦ (q₁.1.2 s).ofLp) + (fun s ↦ (q₂.1.2 s).ofLp) := rfl
        have hv : (fun s : Fin (N + 1) ↦ ((q₁ + q₂).2 s).ofLp) =
            (fun s ↦ (q₁.2 s).ofLp) + (fun s ↦ (q₂.2 s).ofLp) := rfl
        rw [hx, hw, hv, truncSeq_add, truncSeq_add, hadd]
      map_smul' := fun c q ↦ by
        have hx : (c • q).1.1.ofLp = c • q.1.1.ofLp := rfl
        have hw : (fun s : Fin N ↦ ((c • q).1.2 s).ofLp) = c • fun s ↦ (q.1.2 s).ofLp := rfl
        have hv : (fun s : Fin (N + 1) ↦ ((c • q).2 s).ofLp) =
            c • fun s ↦ (q.2 s).ofLp := rfl
        rw [hx, hw, hv, truncSeq_smul, truncSeq_smul, hsmul]; rfl }
  have hΦ : ∀ ω, Φ (shockTuple x₀ w v N ω) =
      G (x₀ ω) (fun s ↦ w s ω) (fun s ↦ v s ω) := fun ω ↦
    hcongr (x₀ ω) _ _ _ _
      (fun s hs ↦ truncSeq_eq_of_lt (fun r ↦ w r ω) hs)
      (fun s hs ↦ truncSeq_eq_of_lt (fun r ↦ v r ω) (Nat.lt_succ_of_le hs))
  convert (hasGaussianLaw_shockTuple hshocks N).map_fun Φ.toContinuousLinearMap using 1
  funext ω; exact (hΦ ω).symm

private lemma measurable_mulVec_const' {Ω ι κ : Type*} [Fintype ι] [MeasurableSpace Ω]
    (M : Matrix κ ι ℝ) {f : Ω → ι → ℝ} (hf : Measurable f) : Measurable (fun ω ↦ M *ᵥ f ω) :=
  measurable_pi_iff.mpr fun _ ↦ Finset.measurable_sum Finset.univ fun j _ ↦
    measurable_const.mul ((measurable_pi_apply j).comp hf)

private lemma moments_centered_gaussian {Ω d : Type*} [MeasurableSpace Ω] [Fintype d]
    [DecidableEq d] {μ : Measure Ω} {X : Ω → d → ℝ} {S : Matrix d d ℝ}
    (hS : S.PosSemidef)
    (hLaw : HasLaw (fun ω ↦ toLp 2 (X ω)) (multivariateGaussian 0 S) μ) :
    (∀ i, MemLp (fun ω ↦ X ω i) 2 μ) ∧ vecMean μ X = 0 ∧ vecCov μ X = S :=
  moments_of_hasLaw_multivariateGaussian hS (m := 0) (by simpa only [toLp_zero] using hLaw)

private lemma joseph_identity_kalman {nx ny : Type*} [Fintype nx] [DecidableEq nx]
    [Fintype ny] [DecidableEq ny] (C : Matrix ny nx ℝ) {S : Matrix nx nx ℝ}
    {SigmaV : Matrix ny ny ℝ} (hunit : IsUnit (Matrix.kalmanInnovationCov C S SigmaV)) :
    let F := Matrix.kalmanGain C S SigmaV
    ((1 : Matrix nx nx ℝ) - F * C) * S * ((1 : Matrix nx nx ℝ) - F * C)ᵀ + F * SigmaV * Fᵀ =
      Matrix.kalmanCovUpdate C S SigmaV := by
  intro F
  have hmul := Matrix.kalmanGain_mul_kalmanInnovationCov C hunit
  have h1 : F * C * S * Cᵀ + F * SigmaV = S * Cᵀ := by
    rw [Matrix.kalmanInnovationCov_def, Matrix.mul_add] at hmul
    simpa only [Matrix.mul_assoc] using hmul
  have hcancel : ((1 : Matrix nx nx ℝ) - F * C) * S * Cᵀ = F * SigmaV := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.sub_mul, ← h1]; abel
  have hcf : ((1 : Matrix nx nx ℝ) - F * C) * S * (Cᵀ * Fᵀ) = F * SigmaV * Fᵀ := by
    rw [← Matrix.mul_assoc (((1 : Matrix nx nx ℝ) - F * C) * S) Cᵀ Fᵀ, hcancel]
  rw [Matrix.kalmanCovUpdate_def, Matrix.transpose_sub, Matrix.transpose_one,
    Matrix.transpose_mul, Matrix.mul_sub, Matrix.mul_one, hcf, sub_add_cancel]

private lemma noiseOnlyPredErr_indepFun_v_succ {nx ny Ω Ωaux : Type*}
    [Fintype nx] [Fintype ny] [DecidableEq nx] [DecidableEq ny]
    [MeasurableSpace Ω] [MeasurableSpace Ωaux]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (A : Matrix nx nx ℝ) (C : Matrix ny nx ℝ) (F : Matrix nx ny ℝ)
    {S SigmaW : Matrix nx nx ℝ} {SigmaV : Matrix ny ny ℝ}
    {aux : Ω → Ωaux} {x₀ : Ω → nx → ℝ} {w : ℕ → Ω → nx → ℝ} {v : ℕ → Ω → ny → ℝ}
    (hshocks : IsGaussianLQGShocks μ S SigmaW SigmaV aux x₀ w v) (t : ℕ) :
    (fun ω ↦ noiseOnlyPredErr A C F (x₀ ω) (fun s ↦ w s ω) (fun s ↦ v s ω) (t + 1)) ⟂ᵢ[μ]
      v (t + 1) := by
  let φz : ((nx → ℝ) × (Fin (t + 1) → nx → ℝ)) × (Fin (t + 1) → ny → ℝ) → (nx → ℝ) :=
    fun q ↦ noiseOnlyPredErr A C F q.1.1 (truncSeq q.1.2) (truncSeq q.2) (t + 1)
  have hm_w : ∀ s, Measurable (fun q : ((nx → ℝ) × (Fin (t + 1) → nx → ℝ)) ×
      (Fin (t + 1) → ny → ℝ) ↦ truncSeq q.1.2 s) := fun s ↦ by
    by_cases hs : s < t + 1
    · simp only [truncSeq, hs, ↓reduceDIte]
      exact (measurable_pi_apply (⟨s, hs⟩ : Fin (t + 1))).comp (measurable_snd.comp measurable_fst)
    · simp only [truncSeq, hs, ↓reduceDIte]; exact measurable_const
  have hm_v : ∀ s, Measurable (fun q : ((nx → ℝ) × (Fin (t + 1) → nx → ℝ)) ×
      (Fin (t + 1) → ny → ℝ) ↦ truncSeq q.2 s) := fun s ↦ by
    by_cases hs : s < t + 1
    · simp only [truncSeq, hs, ↓reduceDIte]
      exact (measurable_pi_apply (⟨s, hs⟩ : Fin (t + 1))).comp measurable_snd
    · simp only [truncSeq, hs, ↓reduceDIte]; exact measurable_const
  have hφz_m : Measurable φz := by
    simp only [φz, noiseOnlyPredErr]
    exact (measurable_mulVec_const' A (measurable_noiseOnlyError A C F
      (measurable_fst.comp measurable_fst) hm_w hm_v t)).add (hm_w t)
  have hφz_eq : ∀ ω, φz (((x₀ ω, fun s : Fin (t + 1) ↦ w s.1 ω),
      fun s : Fin (t + 1) ↦ v s.1 ω)) =
      noiseOnlyPredErr A C F (x₀ ω) (fun s ↦ w s ω) (fun s ↦ v s ω) (t + 1) := by
    intro ω; simp only [φz, noiseOnlyPredErr]
    rw [noiseOnlyError_congr A C F (x₀ ω) t
      (fun s hs ↦ truncSeq_eq_of_lt (fun r ↦ w r ω) (Nat.lt_succ_of_lt hs))
      (fun s hs ↦ truncSeq_eq_of_lt (fun r ↦ v r ω) (Nat.lt_succ_of_le hs)),
      truncSeq_eq_of_lt (fun r ↦ w r ω) (Nat.lt_succ_self t)]
  simpa only [Function.comp_def, id_eq, hφz_eq] using
    (indepFun_past_v hshocks t).comp hφz_m measurable_id

private lemma noiseOnlyOutputPrefix_indepFun_future {nx ny Ω Ωaux : Type*}
    [Fintype nx] [Fintype ny] [DecidableEq nx] [DecidableEq ny]
    [MeasurableSpace Ω] [MeasurableSpace Ωaux]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (A : Matrix nx nx ℝ) (C : Matrix ny nx ℝ)
    {S SigmaW : Matrix nx nx ℝ} {SigmaV : Matrix ny ny ℝ}
    {aux : Ω → Ωaux} {x₀ : Ω → nx → ℝ} {w : ℕ → Ω → nx → ℝ} {v : ℕ → Ω → ny → ℝ}
    (hshocks : IsGaussianLQGShocks μ S SigmaW SigmaV aux x₀ w v) (t : ℕ) :
    (fun ω ↦ noiseOnlyOutputPrefix A C (x₀ ω) (fun s ↦ w s ω) (fun s ↦ v s ω) t) ⟂ᵢ[μ]
      (fun ω ↦ (w t ω, v (t + 1) ω)) := by
  let φy : ((nx → ℝ) × (Fin t → nx → ℝ)) × (Fin (t + 1) → ny → ℝ) → (Fin (t + 1) → ny → ℝ) :=
    fun q ↦ noiseOnlyOutputPrefix A C q.1.1 (truncSeq q.1.2) (truncSeq q.2) t
  have hm_w : ∀ s, Measurable (fun q : ((nx → ℝ) × (Fin t → nx → ℝ)) ×
      (Fin (t + 1) → ny → ℝ) ↦ truncSeq q.1.2 s) := fun s ↦ by
    by_cases hs : s < t
    · simp only [truncSeq, hs, ↓reduceDIte]
      exact (measurable_pi_apply (⟨s, hs⟩ : Fin t)).comp (measurable_snd.comp measurable_fst)
    · simp only [truncSeq, hs, ↓reduceDIte]; exact measurable_const
  have hm_v : ∀ s, Measurable (fun q : ((nx → ℝ) × (Fin t → nx → ℝ)) ×
      (Fin (t + 1) → ny → ℝ) ↦ truncSeq q.2 s) := fun s ↦ by
    by_cases hs : s < t + 1
    · simp only [truncSeq, hs, ↓reduceDIte]
      exact (measurable_pi_apply (⟨s, hs⟩ : Fin (t + 1))).comp measurable_snd
    · simp only [truncSeq, hs, ↓reduceDIte]; exact measurable_const
  have hφy_m : Measurable φy :=
    measurable_noiseOnlyOutputPrefix A C (measurable_fst.comp measurable_fst) hm_w hm_v t
  have hφy_eq : ∀ ω, φy (((x₀ ω, fun s : Fin t ↦ w s.1 ω),
      fun s : Fin (t + 1) ↦ v s.1 ω)) =
      noiseOnlyOutputPrefix A C (x₀ ω) (fun s ↦ w s ω) (fun s ↦ v s ω) t := fun ω ↦
    noiseOnlyOutputPrefix_congr A C (x₀ ω) t
      (fun s hs ↦ truncSeq_eq_of_lt (fun r ↦ w r ω) hs)
      (fun s hs ↦ truncSeq_eq_of_lt (fun r ↦ v r ω) (Nat.lt_succ_of_le hs))
  simpa only [Function.comp_def, id_eq, hφy_eq] using
    (indepFun_past_future hshocks t).comp hφy_m measurable_id

end PredErrAndProjection

section KalmanFilterMoments

private lemma cov_kalman_innov_eq_zero {nx ny Ω : Type*}
    [Fintype nx] [DecidableEq nx] [Fintype ny] [DecidableEq ny] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (C : Matrix ny nx ℝ) {S : Matrix nx nx ℝ} {SigmaV : Matrix ny ny ℝ}
    (hunit : IsUnit (Matrix.kalmanInnovationCov C S SigmaV))
    {Z : Ω → nx → ℝ} {V : Ω → ny → ℝ}
    (hZ : ∀ i, MemLp (fun ω ↦ Z ω i) 2 μ) (hV : ∀ j, MemLp (fun ω ↦ V ω j) 2 μ)
    (hZV : Z ⟂ᵢ[μ] V) (hcZ : vecCov μ Z = S) (hcV : vecCov μ V = SigmaV) :
    let F := Matrix.kalmanGain C S SigmaV
    ∀ i j, cov[fun ω ↦ (((1 : Matrix nx nx ℝ) - F * C) *ᵥ Z ω - F *ᵥ V ω) i,
      fun ω ↦ (C *ᵥ Z ω + V ω) j; μ] = 0 := by
  intro F i j
  let FC_err : Matrix nx nx ℝ := (1 : Matrix nx nx ℝ) - F * C
  have hgain_cancel : FC_err * S * Cᵀ - F * SigmaV = 0 := by
    have hmul := Matrix.kalmanGain_mul_kalmanInnovationCov C hunit
    have h1 : F * C * S * Cᵀ + F * SigmaV = S * Cᵀ := by
      rw [Matrix.kalmanInnovationCov_def, Matrix.mul_add] at hmul
      simpa only [Matrix.mul_assoc] using hmul
    dsimp only [FC_err]
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.sub_mul, ← h1]
    abel
  have hCZ := memLp_mulVec C hZ
  have hFCZ := memLp_mulVec FC_err hZ
  have hFV := memLp_mulVec F hV
  have hunc1 : IsVecUncorrelated μ (fun ω ↦ FC_err *ᵥ Z ω) V :=
    isVecUncorrelated_mulVec_left hZ hV (hZV.isVecUncorrelated hZ hV) FC_err
  have hunc2 : IsVecUncorrelated μ (fun ω ↦ F *ᵥ V ω) (fun ω ↦ C *ᵥ Z ω) :=
    isVecUncorrelated_mulVec_right hFV hZ
      (isVecUncorrelated_mulVec_left hV hZ (hZV.symm.isVecUncorrelated hV hZ) F) C
  change cov[(fun ω ↦ (FC_err *ᵥ Z ω) i) - (fun ω ↦ (F *ᵥ V ω) i),
    (fun ω ↦ (C *ᵥ Z ω) j) + (fun ω ↦ V ω j); μ] = 0
  rw [covariance_sub_left (hFCZ i) (hFV i) ((hCZ j).add (hV j)),
    covariance_add_right (hFCZ i) (hCZ j) (hV j),
    covariance_add_right (hFV i) (hCZ j) (hV j)]
  have hc1 : cov[fun ω ↦ (FC_err *ᵥ Z ω) i, fun ω ↦ (C *ᵥ Z ω) j; μ] =
      (FC_err * S * Cᵀ) i j := by
    have h1 : ∀ ω, (FC_err *ᵥ Z ω) i = ∑ a, FC_err i a * Z ω a := fun _ ↦ rfl
    have h2 : ∀ ω, (C *ᵥ Z ω) j = ∑ b, C j b * Z ω b := fun _ ↦ rfl
    simp_rw [h1, h2]
    rw [covariance_fun_sum_fun_sum (fun a ↦ (hZ a).const_mul _) (fun b ↦ (hZ b).const_mul _)]
    simp only [covariance_const_mul_left, covariance_const_mul_right,
      show ∀ a b, cov[fun ω ↦ Z ω a, fun ω ↦ Z ω b; μ] = S a b from fun a b ↦ by
        rw [← vecCov_apply, hcZ],
      Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ by ring
  have hc4 : cov[fun ω ↦ (F *ᵥ V ω) i, fun ω ↦ V ω j; μ] = (F * SigmaV) i j := by
    have h1 : ∀ ω, (F *ᵥ V ω) i = ∑ a, F i a * V ω a := fun _ ↦ rfl
    simp_rw [h1]
    rw [covariance_fun_sum_left (fun a ↦ (hV a).const_mul _) (hV j)]
    simp only [covariance_const_mul_left,
      show ∀ a, cov[fun ω ↦ V ω a, fun ω ↦ V ω j; μ] = SigmaV a j from fun a ↦ by
        rw [← vecCov_apply, hcV],
      Matrix.mul_apply]
  rw [hc1, hunc1 i j, hunc2 i j, hc4, add_zero, zero_add]
  simpa using congr_fun (congr_fun hgain_cancel i) j

private lemma cov_noiseOnlyFilteredState_eq_zero {nx ny Ω : Type*}
    [Fintype nx] [Fintype ny] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ]
    (A : Matrix nx nx ℝ) (C : Matrix ny nx ℝ) (F : Matrix nx ny ℝ)
    {Z : Ω → ℝ} (hZ : MemLp Z 2 μ)
    {x₀ : Ω → nx → ℝ} {w : ℕ → Ω → nx → ℝ} {v : ℕ → Ω → ny → ℝ}
    (hx₀ : ∀ i, MemLp (fun ω ↦ x₀ ω i) 2 μ)
    (hw : ∀ k i, MemLp (fun ω ↦ w k ω i) 2 μ)
    (hv : ∀ k j, MemLp (fun ω ↦ v k ω j) 2 μ)
    (m : ℕ) (hcov : ∀ s ≤ m, ∀ j,
      cov[Z, fun ω ↦ noiseOnlyOutput A C (x₀ ω) (fun r ↦ w r ω) (fun r ↦ v r ω) s j; μ] = 0) :
    ∀ i, cov[Z, fun ω ↦ noiseOnlyFilteredState A C F (x₀ ω)
      (fun r ↦ w r ω) (fun r ↦ v r ω) m i; μ] = 0 := by
  induction m with
  | zero =>
    intro i
    have h0 : (fun ω ↦ noiseOnlyFilteredState A C F (x₀ ω) (fun r ↦ w r ω) (fun r ↦ v r ω) 0 i) =
        fun ω ↦ ∑ j : ny, F i j * noiseOnlyOutput A C (x₀ ω) (fun r ↦ w r ω)
          (fun r ↦ v r ω) 0 j := by
      funext ω; simp [noiseOnlyFilteredState_zero, Matrix.mulVec, dotProduct]
    rw [h0, covariance_fun_sum_right (fun j ↦ (memLp_noiseOnlyOutput A C hx₀ hw hv 0 j).const_mul _)
      hZ]
    exact Finset.sum_eq_zero fun j _ ↦ by
      rw [covariance_const_mul_right, hcov 0 le_rfl j, mul_zero]
  | succ m ih =>
    intro i
    have hih := ih fun s hs j ↦ hcov s (Nat.le_succ_of_le hs) j
    have hxm := memLp_noiseOnlyFilteredState A C F hx₀ hw hv m
    have hym := memLp_noiseOnlyOutput A C hx₀ hw hv (m + 1)
    have hxp : ∀ a, cov[Z, fun ω ↦ (A *ᵥ noiseOnlyFilteredState A C F (x₀ ω)
        (fun r ↦ w r ω) (fun r ↦ v r ω) m) a; μ] = 0 := fun a ↦ by
      have ha : (fun ω ↦ (A *ᵥ noiseOnlyFilteredState A C F (x₀ ω)
          (fun r ↦ w r ω) (fun r ↦ v r ω) m) a) = fun ω ↦ ∑ b, A a b *
            noiseOnlyFilteredState A C F (x₀ ω) (fun r ↦ w r ω) (fun r ↦ v r ω) m b := rfl
      rw [ha, covariance_fun_sum_right (fun b ↦ (hxm b).const_mul _) hZ]
      exact Finset.sum_eq_zero fun b _ ↦ by rw [covariance_const_mul_right, hih b, mul_zero]
    have hCxp : ∀ j, cov[Z, fun ω ↦ (C *ᵥ (A *ᵥ noiseOnlyFilteredState A C F (x₀ ω)
        (fun r ↦ w r ω) (fun r ↦ v r ω) m)) j; μ] = 0 := fun j ↦ by
      have hj : (fun ω ↦ (C *ᵥ (A *ᵥ noiseOnlyFilteredState A C F (x₀ ω)
          (fun r ↦ w r ω) (fun r ↦ v r ω) m)) j) = fun ω ↦ ∑ a, C j a *
            (A *ᵥ noiseOnlyFilteredState A C F (x₀ ω) (fun r ↦ w r ω) (fun r ↦ v r ω) m) a := rfl
      rw [hj, covariance_fun_sum_right (fun a ↦ (memLp_mulVec A hxm a).const_mul _) hZ]
      exact Finset.sum_eq_zero fun a _ ↦ by rw [covariance_const_mul_right, hxp a, mul_zero]
    have hres : ∀ j, cov[Z, fun ω ↦ noiseOnlyOutput A C (x₀ ω) (fun r ↦ w r ω)
        (fun r ↦ v r ω) (m + 1) j - (C *ᵥ (A *ᵥ noiseOnlyFilteredState A C F (x₀ ω)
          (fun r ↦ w r ω) (fun r ↦ v r ω) m)) j; μ] = 0 := fun j ↦ by
      rw [covariance_fun_sub_right hZ (hym j) (memLp_mulVec C (memLp_mulVec A hxm) j),
        hcov (m + 1) le_rfl j, hCxp j, sub_zero]
    let sumTerm : Ω → ℝ := fun ω ↦ ∑ j : ny, F i j *
      (noiseOnlyOutput A C (x₀ ω) (fun r ↦ w r ω) (fun r ↦ v r ω) (m + 1) j -
        (C *ᵥ (A *ᵥ noiseOnlyFilteredState A C F (x₀ ω) (fun r ↦ w r ω)
          (fun r ↦ v r ω) m)) j)
    have hterm_mem : ∀ j : ny, MemLp (fun ω ↦ F i j *
        (noiseOnlyOutput A C (x₀ ω) (fun r ↦ w r ω) (fun r ↦ v r ω) (m + 1) j -
          (C *ᵥ (A *ᵥ noiseOnlyFilteredState A C F (x₀ ω) (fun r ↦ w r ω)
            (fun r ↦ v r ω) m)) j)) 2 μ := fun j ↦
      ((hym j).sub (memLp_mulVec C (memLp_mulVec A hxm) j)).const_mul (F i j)
    have hsucc : (fun ω ↦ noiseOnlyFilteredState A C F (x₀ ω) (fun r ↦ w r ω) (fun r ↦ v r ω)
        (m + 1) i) =
        (fun ω ↦ (A *ᵥ noiseOnlyFilteredState A C F (x₀ ω) (fun r ↦ w r ω)
          (fun r ↦ v r ω) m) i) + sumTerm := by
      funext ω; rw [noiseOnlyFilteredState_succ]; rfl
    rw [hsucc, covariance_add_right hZ (memLp_mulVec A hxm i) (memLp_finsetSum Finset.univ
      fun j _ ↦ hterm_mem j), covariance_fun_sum_right hterm_mem hZ, hxp i, zero_add]
    exact Finset.sum_eq_zero fun j _ ↦ by rw [covariance_const_mul_right, hres j, mul_zero]

private lemma noiseOnly_induction {nx ny Ω Ωaux : Type*}
    [Fintype nx] [Fintype ny] [DecidableEq nx] [DecidableEq ny]
    [MeasurableSpace Ω] [MeasurableSpace Ωaux]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (A : Matrix nx nx ℝ) (C : Matrix ny nx ℝ)
    {S SigmaW : Matrix nx nx ℝ} {SigmaV : Matrix ny ny ℝ}
    (hS : S.PosSemidef) (hSigmaW : SigmaW.PosSemidef) (hSigmaV : SigmaV.PosSemidef)
    (hunit : IsUnit (Matrix.kalmanInnovationCov C S SigmaV))
    (hS_dare : Matrix.kalmanCovStep A C SigmaW SigmaV S = S)
    {aux : Ω → Ωaux} {x₀ : Ω → nx → ℝ} {w : ℕ → Ω → nx → ℝ} {v : ℕ → Ω → ny → ℝ}
    (hshocks : IsGaussianLQGShocks μ S SigmaW SigmaV aux x₀ w v) :
    let F := Matrix.kalmanGain C S SigmaV
    ∀ t : ℕ,
      vecMean μ (fun ω ↦ noiseOnlyPredErr A C F (x₀ ω) (fun s ↦ w s ω) (fun s ↦ v s ω) t) = 0 ∧
      vecMean μ (fun ω ↦ noiseOnlyError A C F (x₀ ω) (fun s ↦ w s ω) (fun s ↦ v s ω) t) = 0 ∧
      vecCov μ (fun ω ↦ noiseOnlyPredErr A C F (x₀ ω) (fun s ↦ w s ω) (fun s ↦ v s ω) t) = S ∧
      vecCov μ (fun ω ↦ noiseOnlyError A C F (x₀ ω) (fun s ↦ w s ω) (fun s ↦ v s ω) t) =
        Matrix.kalmanCovUpdate C S SigmaV ∧
      IndepFun
        (fun ω ↦ noiseOnlyError A C F (x₀ ω) (fun s ↦ w s ω) (fun s ↦ v s ω) t)
        (fun ω ↦ noiseOnlyOutputPrefix A C (x₀ ω) (fun s ↦ w s ω) (fun s ↦ v s ω) t) μ := by
  intro F t
  let FC_err : Matrix nx nx ℝ := (1 : Matrix nx nx ℝ) - F * C
  have hx₀_mom := moments_centered_gaussian hS hshocks.hasLaw_x₀
  have hw_mom : ∀ k, (∀ i, MemLp (fun ω ↦ w k ω i) 2 μ) ∧ vecMean μ (w k) = 0 ∧
      vecCov μ (w k) = SigmaW := fun k ↦
    moments_centered_gaussian hSigmaW (hshocks.hasLaw_w k)
  have hv_mom : ∀ k, (∀ j, MemLp (fun ω ↦ v k ω j) 2 μ) ∧ vecMean μ (v k) = 0 ∧
      vecCov μ (v k) = SigmaV := fun k ↦
    moments_centered_gaussian hSigmaV (hshocks.hasLaw_v k)
  have hjoseph :
      FC_err * S * FC_errᵀ + F * SigmaV * Fᵀ = Matrix.kalmanCovUpdate C S SigmaV :=
    joseph_identity_kalman C hunit
  have hgauss_err : ∀ k, HasGaussianLaw (fun ω ↦
      (fun i : nx ↦ noiseOnlyError A C F (x₀ ω) (fun s ↦ w s ω) (fun s ↦ v s ω) k i,
       fun p : Fin (k + 1) × ny ↦
        noiseOnlyOutputPrefix A C (x₀ ω) (fun s ↦ w s ω) (fun s ↦ v s ω) k p.1 p.2)) μ :=
    fun k ↦ hasGaussianLaw_shockLinear hshocks k
      (fun x w v ↦ (noiseOnlyError A C F x w v k,
        fun p : Fin (k + 1) × ny ↦ noiseOnlyOutputPrefix A C x w v k p.1 p.2))
      (fun x₁ x₂ w₁ w₂ v₁ v₂ ↦ by
        ext <;> simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply,
          noiseOnlyError_add, noiseOnlyOutputPrefix_apply, noiseOnlyOutput_add])
      (fun c x w v ↦ by
        ext <;> simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
          noiseOnlyError_smul, noiseOnlyOutputPrefix_apply, noiseOnlyOutput_smul])
      (fun x w₁ w₂ v₁ v₂ hw hv ↦ by
        ext i
        · exact congr_fun (noiseOnlyError_congr A C F x k hw hv) i
        · exact congr_fun (congr_fun (noiseOnlyOutputPrefix_congr A C x k hw hv) i.1) i.2)
  induction t with
  | zero =>
    have he_eq : (fun ω ↦ noiseOnlyError A C F (x₀ ω) (fun s ↦ w s ω) (fun s ↦ v s ω) 0) =
        fun ω ↦ FC_err *ᵥ x₀ ω - F *ᵥ v 0 ω := by
      funext ω; exact noiseOnlyError_zero_eq A C F (x₀ ω) (fun s ↦ w s ω) (fun s ↦ v s ω)
    have hx₀_v₀ : x₀ ⟂ᵢ[μ] (v 0) :=
      hshocks.indep_x₀w_v.comp measurable_fst (measurable_pi_apply 0)
    have hm_e : vecMean μ (fun ω ↦ noiseOnlyError A C F (x₀ ω)
        (fun s ↦ w s ω) (fun s ↦ v s ω) 0) = 0 := by
      rw [he_eq, vecMean_sub
        (fun i ↦ (memLp_mulVec FC_err hx₀_mom.1 i).integrable (by simp))
        (fun i ↦ (memLp_mulVec F (hv_mom 0).1 i).integrable (by simp)),
        vecMean_mulVec FC_err (fun i ↦ (hx₀_mom.1 i).integrable (by simp)),
        vecMean_mulVec F (fun j ↦ ((hv_mom 0).1 j).integrable (by simp)),
        hx₀_mom.2.1, (hv_mom 0).2.1]
      simp
    have hcov_e : vecCov μ (fun ω ↦ noiseOnlyError A C F (x₀ ω)
        (fun s ↦ w s ω) (fun s ↦ v s ω) 0) = Matrix.kalmanCovUpdate C S SigmaV := by
      rw [he_eq, vecCov_mulVec_sub_mulVec_indep FC_err F hx₀_mom.1 (hv_mom 0).1 hx₀_v₀,
        hx₀_mom.2.2, (hv_mom 0).2.2, hjoseph]
    have hind0 :
        IndepFun (fun ω ↦ noiseOnlyError A C F (x₀ ω) (fun s ↦ w s ω) (fun s ↦ v s ω) 0)
          (fun ω ↦ noiseOnlyOutputPrefix A C (x₀ ω) (fun s ↦ w s ω) (fun s ↦ v s ω) 0) μ := by
      have hcov_zero : ∀ (i : nx) (p : Fin 1 × ny),
          cov[fun ω ↦ noiseOnlyError A C F (x₀ ω) (fun s ↦ w s ω) (fun s ↦ v s ω) 0 i,
              fun ω ↦ noiseOnlyOutputPrefix A C (x₀ ω) (fun s ↦ w s ω) (fun s ↦ v s ω) 0 p.1 p.2;
              μ] = 0 := by
        intro i ⟨s, j⟩
        obtain rfl : s = 0 := Subsingleton.elim s 0
        have he_i : (fun ω ↦ noiseOnlyError A C F (x₀ ω) (fun r ↦ w r ω) (fun r ↦ v r ω) 0 i) =
            fun ω ↦ (FC_err *ᵥ x₀ ω - F *ᵥ v 0 ω) i := funext fun ω ↦
          congr_fun (noiseOnlyError_zero_eq A C F (x₀ ω) (fun r ↦ w r ω) (fun r ↦ v r ω)) i
        have hy_j : (fun ω ↦ noiseOnlyOutputPrefix A C (x₀ ω) (fun r ↦ w r ω)
            (fun r ↦ v r ω) 0 0 j) = fun ω ↦ (C *ᵥ x₀ ω + v 0 ω) j := by
          funext ω; simp [noiseOnlyOutputPrefix_apply, noiseOnlyOutput_apply, noiseOnlyState_zero]
        rw [he_i, hy_j]
        exact cov_kalman_innov_eq_zero C hunit hx₀_mom.1 (hv_mom 0).1 hx₀_v₀
          hx₀_mom.2.2 (hv_mom 0).2.2 i j
      let ψ : (Fin 1 × ny → ℝ) → Fin 1 → ny → ℝ := fun f s j ↦ f (s, j)
      simpa only [Function.comp_def, id_eq, ψ] using
        ((hgauss_err 0).indepFun_of_covariance_eval hcov_zero).comp measurable_id
          (measurable_pi_iff.mpr fun s ↦ measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (s, j))
    exact ⟨hx₀_mom.2.1, hm_e, hx₀_mom.2.2, hcov_e, hind0⟩
  | succ t ih =>
    obtain ⟨_, ih_me0, _, ih_ce, ih_ind⟩ := ih
    have ih_me := memLp_noiseOnlyError A C F hx₀_mom.1 (fun k ↦ (hw_mom k).1)
      (fun k ↦ (hv_mom k).1) t
    have hme_past : ∃ φe : ((nx → ℝ) × (Fin t → nx → ℝ)) × (Fin (t + 1) → ny → ℝ) → (nx → ℝ),
        Measurable φe ∧ (∀ ω, φe (((x₀ ω, fun s : Fin t ↦ w s.1 ω),
          fun s : Fin (t + 1) ↦ v s.1 ω)) =
          noiseOnlyError A C F (x₀ ω) (fun s ↦ w s ω) (fun s ↦ v s ω) t) := by
      refine ⟨fun q ↦ noiseOnlyError A C F q.1.1 (truncSeq q.1.2) (truncSeq q.2) t, ?_, ?_⟩
      · exact measurable_noiseOnlyError A C F (measurable_fst.comp measurable_fst)
          (fun s ↦ by
            by_cases hs : s < t
            · simp only [truncSeq, hs, ↓reduceDIte]
              exact (measurable_pi_apply (⟨s, hs⟩ : Fin t)).comp
                (measurable_snd.comp measurable_fst)
            · simp only [truncSeq, hs, ↓reduceDIte]; exact measurable_const)
          (fun s ↦ by
            by_cases hs : s < t + 1
            · simp only [truncSeq, hs, ↓reduceDIte]
              exact (measurable_pi_apply (⟨s, hs⟩ : Fin (t + 1))).comp measurable_snd
            · simp only [truncSeq, hs, ↓reduceDIte]; exact measurable_const) t
      · intro ω
        exact noiseOnlyError_congr A C F (x₀ ω) t
          (fun s hs ↦ truncSeq_eq_of_lt (fun r ↦ w r ω) hs)
          (fun s hs ↦ truncSeq_eq_of_lt (fun r ↦ v r ω) (Nat.lt_succ_of_le hs))
    obtain ⟨φe, hφe_m, hφe_eq⟩ := hme_past
    have hpf := indepFun_past_future hshocks t
    have he_wt : (fun ω ↦ noiseOnlyError A C F (x₀ ω) (fun s ↦ w s ω) (fun s ↦ v s ω) t) ⟂ᵢ[μ]
        (w t) := by
      simpa only [Function.comp_def, hφe_eq] using hpf.comp hφe_m measurable_fst
    have hpref_wtvt := noiseOnlyOutputPrefix_indepFun_future A C hshocks t
    have hz_def_t1 :
        (fun ω ↦ noiseOnlyPredErr A C F (x₀ ω) (fun s ↦ w s ω) (fun s ↦ v s ω) (t + 1)) =
          fun ω ↦ A *ᵥ noiseOnlyError A C F (x₀ ω) (fun s ↦ w s ω) (fun s ↦ v s ω) t +
            w t ω := rfl
    have hz_mem : ∀ i, MemLp (fun ω ↦
        noiseOnlyPredErr A C F (x₀ ω) (fun s ↦ w s ω) (fun s ↦ v s ω) (t + 1) i) 2 μ := fun i ↦ by
      change MemLp (fun ω ↦ (A *ᵥ noiseOnlyError A C F (x₀ ω) (fun s ↦ w s ω)
        (fun s ↦ v s ω) t + w t ω) i) 2 μ
      exact (memLp_mulVec A ih_me i).add ((hw_mom t).1 i)
    have hz_mean : vecMean μ (fun ω ↦
        noiseOnlyPredErr A C F (x₀ ω) (fun s ↦ w s ω) (fun s ↦ v s ω) (t + 1)) = 0 := by
      rw [hz_def_t1, vecMean_add
        (fun i ↦ (memLp_mulVec A ih_me i).integrable (by simp))
        (fun i ↦ ((hw_mom t).1 i).integrable (by simp)),
        vecMean_mulVec A (fun i ↦ (ih_me i).integrable (by simp)), ih_me0, (hw_mom t).2.1]
      simp
    have hcov_z : vecCov μ (fun ω ↦
        noiseOnlyPredErr A C F (x₀ ω) (fun s ↦ w s ω) (fun s ↦ v s ω) (t + 1)) = S := by
      have hunc : IsVecUncorrelated μ
          (fun ω ↦ A *ᵥ noiseOnlyError A C F (x₀ ω) (fun s ↦ w s ω) (fun s ↦ v s ω) t) (w t) :=
        isVecUncorrelated_mulVec_left ih_me (hw_mom t).1
          (he_wt.isVecUncorrelated ih_me (hw_mom t).1) A
      rw [hz_def_t1, vecCov_add_of_isVecUncorrelated (memLp_mulVec A ih_me) (hw_mom t).1 hunc,
        vecCov_mulVec A ih_me, ih_ce, (hw_mom t).2.2, ← Matrix.kalmanCovStep_def, hS_dare]
    have hz_vt1 := noiseOnlyPredErr_indepFun_v_succ A C F hshocks t
    have he_t1_eq :
        (fun ω ↦ noiseOnlyError A C F (x₀ ω) (fun s ↦ w s ω) (fun s ↦ v s ω) (t + 1)) =
          fun ω ↦ FC_err *ᵥ noiseOnlyPredErr A C F (x₀ ω) (fun s ↦ w s ω)
            (fun s ↦ v s ω) (t + 1) - F *ᵥ v (t + 1) ω := by
      funext ω; exact noiseOnlyError_succ_eq A C F (x₀ ω) (fun s ↦ w s ω) (fun s ↦ v s ω) t
    have he_mean : vecMean μ (fun ω ↦
        noiseOnlyError A C F (x₀ ω) (fun s ↦ w s ω) (fun s ↦ v s ω) (t + 1)) = 0 := by
      rw [he_t1_eq, vecMean_sub
        (fun i ↦ (memLp_mulVec FC_err hz_mem i).integrable (by simp))
        (fun i ↦ (memLp_mulVec F (hv_mom (t + 1)).1 i).integrable (by simp)),
        vecMean_mulVec FC_err (fun i ↦ (hz_mem i).integrable (by simp)),
        vecMean_mulVec F (fun j ↦ ((hv_mom (t + 1)).1 j).integrable (by simp)),
        hz_mean, (hv_mom (t + 1)).2.1]
      simp
    have hcov_e : vecCov μ (fun ω ↦
        noiseOnlyError A C F (x₀ ω) (fun s ↦ w s ω) (fun s ↦ v s ω) (t + 1)) =
        Matrix.kalmanCovUpdate C S SigmaV := by
      rw [he_t1_eq, vecCov_mulVec_sub_mulVec_indep FC_err F hz_mem (hv_mom (t + 1)).1 hz_vt1,
        hcov_z, (hv_mom (t + 1)).2.2, hjoseph]
    have he1_me := memLp_noiseOnlyError A C F hx₀_mom.1 (fun k ↦ (hw_mom k).1)
      (fun k ↦ (hv_mom k).1) (t + 1)
    have hcov_zero_prev : ∀ (i : nx) (s : Fin (t + 1)) (j : ny),
        cov[fun ω ↦ noiseOnlyError A C F (x₀ ω) (fun r ↦ w r ω) (fun r ↦ v r ω) (t + 1) i,
            fun ω ↦ noiseOnlyOutput A C (x₀ ω) (fun r ↦ w r ω) (fun r ↦ v r ω) s.1 j; μ] =
          0 := by
      intro i s j
      have hy_sj := memLp_noiseOnlyOutput A C hx₀_mom.1 (fun k ↦ (hw_mom k).1)
        (fun k ↦ (hv_mom k).1) s.1 j
      have h_et_y : ∀ a, cov[fun ω ↦ noiseOnlyError A C F (x₀ ω) (fun r ↦ w r ω)
          (fun r ↦ v r ω) t a, fun ω ↦ noiseOnlyOutput A C (x₀ ω) (fun r ↦ w r ω)
            (fun r ↦ v r ω) s.1 j; μ] = 0 := fun a ↦ by
        have hcomp := (ih_ind.comp (measurable_pi_apply a)
          ((measurable_pi_apply j).comp (measurable_pi_apply s))).covariance_eq_zero
          (ih_me a) (by simpa only [Function.comp_def, noiseOnlyOutputPrefix_apply] using hy_sj)
        simpa only [Function.comp_def, noiseOnlyOutputPrefix_apply] using hcomp
      have h_wt_y : ∀ a, cov[fun ω ↦ w t ω a, fun ω ↦ noiseOnlyOutput A C (x₀ ω)
          (fun r ↦ w r ω) (fun r ↦ v r ω) s.1 j; μ] = 0 := fun a ↦ by
        have hcomp := (hpref_wtvt.symm.comp ((measurable_pi_apply a).comp measurable_fst)
          ((measurable_pi_apply j).comp (measurable_pi_apply s))).covariance_eq_zero
          ((hw_mom t).1 a)
          (by simpa only [Function.comp_def, noiseOnlyOutputPrefix_apply] using hy_sj)
        simpa only [Function.comp_def, noiseOnlyOutputPrefix_apply] using hcomp
      have h_vt1_y : ∀ b, cov[fun ω ↦ v (t + 1) ω b, fun ω ↦ noiseOnlyOutput A C (x₀ ω)
          (fun r ↦ w r ω) (fun r ↦ v r ω) s.1 j; μ] = 0 := fun b ↦ by
        have hcomp := (hpref_wtvt.symm.comp ((measurable_pi_apply b).comp measurable_snd)
          ((measurable_pi_apply j).comp (measurable_pi_apply s))).covariance_eq_zero
          ((hv_mom (t + 1)).1 b)
          (by simpa only [Function.comp_def, noiseOnlyOutputPrefix_apply] using hy_sj)
        simpa only [Function.comp_def, noiseOnlyOutputPrefix_apply] using hcomp
      have h_zt1_y : ∀ a, cov[fun ω ↦ noiseOnlyPredErr A C F (x₀ ω) (fun r ↦ w r ω)
          (fun r ↦ v r ω) (t + 1) a, fun ω ↦ noiseOnlyOutput A C (x₀ ω) (fun r ↦ w r ω)
            (fun r ↦ v r ω) s.1 j; μ] = 0 := fun a ↦ by
        have hsum : (fun ω ↦ noiseOnlyPredErr A C F (x₀ ω) (fun r ↦ w r ω)
            (fun r ↦ v r ω) (t + 1) a) =
            (fun ω ↦ ∑ b, A a b * noiseOnlyError A C F (x₀ ω)
              (fun r ↦ w r ω) (fun r ↦ v r ω) t b) + fun ω ↦ w t ω a := rfl
        rw [hsum, covariance_add_left (memLp_finsetSum Finset.univ fun b _ ↦
          (ih_me b).const_mul _) ((hw_mom t).1 a) hy_sj,
          covariance_fun_sum_left (fun b ↦ (ih_me b).const_mul _) hy_sj]
        rw [Finset.sum_eq_zero fun b _ ↦ by rw [covariance_const_mul_left, h_et_y b, mul_zero],
          h_wt_y a, zero_add]
      have hsum_e : (fun ω ↦ noiseOnlyError A C F (x₀ ω) (fun r ↦ w r ω)
          (fun r ↦ v r ω) (t + 1) i) = fun ω ↦ (∑ a, FC_err i a * noiseOnlyPredErr A C F
            (x₀ ω) (fun r ↦ w r ω) (fun r ↦ v r ω) (t + 1) a) -
            ∑ b, F i b * v (t + 1) ω b := by
        funext ω; rw [congr_fun he_t1_eq ω]; rfl
      rw [hsum_e, covariance_fun_sub_left
        (memLp_finsetSum Finset.univ fun a _ ↦ (hz_mem a).const_mul _)
        (memLp_finsetSum Finset.univ fun b _ ↦ ((hv_mom (t + 1)).1 b).const_mul _) hy_sj,
        covariance_fun_sum_left (fun a ↦ (hz_mem a).const_mul _) hy_sj,
        covariance_fun_sum_left (fun b ↦ ((hv_mom (t + 1)).1 b).const_mul _) hy_sj]
      rw [Finset.sum_eq_zero fun a _ ↦ by rw [covariance_const_mul_left, h_zt1_y a, mul_zero],
        Finset.sum_eq_zero fun b _ ↦ by rw [covariance_const_mul_left, h_vt1_y b, mul_zero],
        sub_zero]
    have hind1 :
        IndepFun (fun ω ↦ noiseOnlyError A C F (x₀ ω) (fun s ↦ w s ω) (fun s ↦ v s ω) (t + 1))
          (fun ω ↦ noiseOnlyOutputPrefix A C (x₀ ω) (fun s ↦ w s ω) (fun s ↦ v s ω) (t + 1))
          μ := by
      have hcov_zero : ∀ (i : nx) (p : Fin (t + 2) × ny),
          cov[fun ω ↦ noiseOnlyError A C F (x₀ ω) (fun s ↦ w s ω) (fun s ↦ v s ω) (t + 1) i,
              fun ω ↦ noiseOnlyOutputPrefix A C (x₀ ω) (fun s ↦ w s ω) (fun s ↦ v s ω)
                (t + 1) p.1 p.2; μ] = 0 := by
        intro i ⟨s, j⟩
        rcases Fin.eq_castSucc_or_eq_last s with ⟨r, rfl⟩ | rfl
        · simpa [noiseOnlyOutputPrefix_apply] using hcov_zero_prev i r j
        · let term1 : Ω → ℝ := fun ω ↦ (C *ᵥ (A *ᵥ noiseOnlyFilteredState A C F (x₀ ω)
            (fun s ↦ w s ω) (fun s ↦ v s ω) t)) j
          let term2 : Ω → ℝ := fun ω ↦ (C *ᵥ noiseOnlyPredErr A C F (x₀ ω) (fun s ↦ w s ω)
            (fun s ↦ v s ω) (t + 1) + v (t + 1) ω) j
          have hy_last : (fun ω ↦ noiseOnlyOutputPrefix A C (x₀ ω) (fun s ↦ w s ω)
              (fun s ↦ v s ω) (t + 1) (Fin.last (t + 1)) j) = term1 + term2 := by
            funext ω
            rw [noiseOnlyOutputPrefix_apply, Fin.val_last]
            exact congr_fun (noiseOnlyOutput_succ_eq_predErr A C F (x₀ ω) (fun s ↦ w s ω)
              (fun s ↦ v s ω) t) j
          have hxm := memLp_noiseOnlyFilteredState A C F hx₀_mom.1 (fun k ↦ (hw_mom k).1)
            (fun k ↦ (hv_mom k).1) t
          have hfilt_zero : ∀ l, cov[fun ω ↦ noiseOnlyError A C F (x₀ ω) (fun s ↦ w s ω)
              (fun s ↦ v s ω) (t + 1) i, fun ω ↦ noiseOnlyFilteredState A C F (x₀ ω)
                (fun s ↦ w s ω) (fun s ↦ v s ω) t l; μ] = 0 :=
            cov_noiseOnlyFilteredState_eq_zero A C F (he1_me i) hx₀_mom.1
              (fun k ↦ (hw_mom k).1) (fun k ↦ (hv_mom k).1) t fun s hs l ↦
                hcov_zero_prev i ⟨s, Nat.lt_succ_of_le hs⟩ l
          have hAx_zero : ∀ a, cov[fun ω ↦ noiseOnlyError A C F (x₀ ω) (fun s ↦ w s ω)
              (fun s ↦ v s ω) (t + 1) i, fun ω ↦ (A *ᵥ noiseOnlyFilteredState A C F (x₀ ω)
                (fun s ↦ w s ω) (fun s ↦ v s ω) t) a; μ] = 0 := fun a ↦ by
            have hsum : (fun ω ↦ (A *ᵥ noiseOnlyFilteredState A C F (x₀ ω)
                (fun s ↦ w s ω) (fun s ↦ v s ω) t) a) = fun ω ↦ ∑ l, A a l *
                  noiseOnlyFilteredState A C F (x₀ ω) (fun s ↦ w s ω) (fun s ↦ v s ω) t l := rfl
            rw [hsum, covariance_fun_sum_right (fun l ↦ (hxm l).const_mul _) (he1_me i)]
            exact Finset.sum_eq_zero fun l _ ↦ by
              rw [covariance_const_mul_right, hfilt_zero l, mul_zero]
          have hCA_zero : cov[fun ω ↦ noiseOnlyError A C F (x₀ ω) (fun s ↦ w s ω)
              (fun s ↦ v s ω) (t + 1) i, term1; μ] = 0 := by
            have hsum : term1 = fun ω ↦ ∑ a, C j a *
                (A *ᵥ noiseOnlyFilteredState A C F (x₀ ω) (fun s ↦ w s ω)
                  (fun s ↦ v s ω) t) a := rfl
            rw [hsum, covariance_fun_sum_right (fun a ↦ (memLp_mulVec A hxm a).const_mul _)
              (he1_me i)]
            exact Finset.sum_eq_zero fun a _ ↦ by
              rw [covariance_const_mul_right, hAx_zero a, mul_zero]
          have hinnov_zero : cov[fun ω ↦ noiseOnlyError A C F (x₀ ω) (fun s ↦ w s ω)
              (fun s ↦ v s ω) (t + 1) i, term2; μ] = 0 := by
            have he_i : (fun ω ↦ noiseOnlyError A C F (x₀ ω) (fun s ↦ w s ω) (fun s ↦ v s ω)
                (t + 1) i) = fun ω ↦ (FC_err *ᵥ noiseOnlyPredErr A C F (x₀ ω)
                  (fun s ↦ w s ω) (fun s ↦ v s ω) (t + 1) - F *ᵥ v (t + 1) ω) i :=
              funext fun ω ↦ congr_fun (congr_fun he_t1_eq ω) i
            rw [he_i]
            exact cov_kalman_innov_eq_zero C hunit hz_mem (hv_mom (t + 1)).1 hz_vt1
              hcov_z (hv_mom (t + 1)).2.2 i j
          have hterm2_mem : MemLp term2 2 μ := by
            change MemLp (fun ω ↦ (C *ᵥ noiseOnlyPredErr A C F (x₀ ω) (fun s ↦ w s ω)
              (fun s ↦ v s ω) (t + 1)) j + v (t + 1) ω j) 2 μ
            exact (memLp_mulVec C hz_mem j).add ((hv_mom (t + 1)).1 j)
          rw [hy_last, covariance_add_right (he1_me i) (memLp_mulVec C (memLp_mulVec A hxm) j)
            hterm2_mem, hCA_zero, hinnov_zero, add_zero]
      let ψ : (Fin (t + 2) × ny → ℝ) → Fin (t + 2) → ny → ℝ := fun f s j ↦ f (s, j)
      simpa only [Function.comp_def, id_eq, ψ] using
        ((hgauss_err (t + 1)).indepFun_of_covariance_eval hcov_zero).comp measurable_id
          (measurable_pi_iff.mpr fun s ↦ measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (s, j))
    exact ⟨hz_mean, he_mean, hcov_z, hcov_e, hind1⟩

/-- Coordinatewise $L^2(\mu)$ integrability of `noiseOnlyError` under `IsGaussianLQGShocks`. -/
theorem memLp_noiseOnlyError_of_gaussian {nx ny Ω Ωaux : Type*}
    [Fintype nx] [Fintype ny] [DecidableEq nx] [DecidableEq ny]
    [MeasurableSpace Ω] [MeasurableSpace Ωaux]
    {μ : Measure Ω} (A : Matrix nx nx ℝ) (C : Matrix ny nx ℝ) (F : Matrix nx ny ℝ)
    {S SigmaW : Matrix nx nx ℝ} {SigmaV : Matrix ny ny ℝ}
    (hS : S.PosSemidef) (hSigmaW : SigmaW.PosSemidef) (hSigmaV : SigmaV.PosSemidef)
    {aux : Ω → Ωaux} {x₀ : Ω → nx → ℝ} {w : ℕ → Ω → nx → ℝ} {v : ℕ → Ω → ny → ℝ}
    (hshocks : IsGaussianLQGShocks μ S SigmaW SigmaV aux x₀ w v) (t : ℕ) (i : nx) :
    MemLp (fun ω ↦ noiseOnlyError A C F (x₀ ω) (fun s ↦ w s ω) (fun s ↦ v s ω) t i) 2 μ := by
  have := hshocks.hasLaw_x₀.hasGaussianLaw.isProbabilityMeasure
  exact memLp_noiseOnlyError A C F
    (moments_centered_gaussian hS hshocks.hasLaw_x₀).1
    (fun k ↦ (moments_centered_gaussian hSigmaW (hshocks.hasLaw_w k)).1)
    (fun k ↦ (moments_centered_gaussian hSigmaV (hshocks.hasLaw_v k)).1) t i

/-- Coordinatewise $L^2(\mu)$ integrability of `noiseOnlyInnov` under `IsGaussianLQGShocks`. -/
theorem memLp_noiseOnlyInnov_of_gaussian {nx ny Ω Ωaux : Type*}
    [Fintype nx] [Fintype ny] [DecidableEq nx] [DecidableEq ny]
    [MeasurableSpace Ω] [MeasurableSpace Ωaux]
    {μ : Measure Ω} (A : Matrix nx nx ℝ) (C : Matrix ny nx ℝ) (F : Matrix nx ny ℝ)
    {S SigmaW : Matrix nx nx ℝ} {SigmaV : Matrix ny ny ℝ}
    (hS : S.PosSemidef) (hSigmaW : SigmaW.PosSemidef) (hSigmaV : SigmaV.PosSemidef)
    {aux : Ω → Ωaux} {x₀ : Ω → nx → ℝ} {w : ℕ → Ω → nx → ℝ} {v : ℕ → Ω → ny → ℝ}
    (hshocks : IsGaussianLQGShocks μ S SigmaW SigmaV aux x₀ w v) (t : ℕ) (i : nx) :
    MemLp (fun ω ↦ noiseOnlyInnov A C F (x₀ ω) (fun s ↦ w s ω) (fun s ↦ v s ω) t i) 2 μ := by
  have := hshocks.hasLaw_x₀.hasGaussianLaw.isProbabilityMeasure
  have hx₀ := (moments_centered_gaussian hS hshocks.hasLaw_x₀).1
  have hw := fun k ↦ (moments_centered_gaussian hSigmaW (hshocks.hasLaw_w k)).1
  have hv := fun k ↦ (moments_centered_gaussian hSigmaV (hshocks.hasLaw_v k)).1
  simp only [noiseOnlyInnov_apply]
  exact memLp_mulVec F (fun j ↦ (memLp_noiseOnlyOutput A C hx₀ hw hv (t + 1) j).sub
    (memLp_mulVec C (memLp_mulVec A (memLp_noiseOnlyFilteredState A C F hx₀ hw hv t)) j)) i

/-- Zero mean of the stationary noise-only estimation error `noiseOnlyError` at every time step. -/
theorem vecMean_noiseOnlyError {nx ny Ω Ωaux : Type*}
    [Fintype nx] [Fintype ny] [DecidableEq nx] [DecidableEq ny]
    [MeasurableSpace Ω] [MeasurableSpace Ωaux]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (A : Matrix nx nx ℝ) (C : Matrix ny nx ℝ)
    {S SigmaW : Matrix nx nx ℝ} {SigmaV : Matrix ny ny ℝ}
    (hS : S.PosSemidef) (hSigmaW : SigmaW.PosSemidef) (hSigmaV : SigmaV.PosSemidef)
    (hunit : IsUnit (Matrix.kalmanInnovationCov C S SigmaV))
    (hS_dare : Matrix.kalmanCovStep A C SigmaW SigmaV S = S)
    {aux : Ω → Ωaux} {x₀ : Ω → nx → ℝ} {w : ℕ → Ω → nx → ℝ} {v : ℕ → Ω → ny → ℝ}
    (hshocks : IsGaussianLQGShocks μ S SigmaW SigmaV aux x₀ w v) (t : ℕ) :
    vecMean μ (fun ω ↦ noiseOnlyError A C (Matrix.kalmanGain C S SigmaV)
      (x₀ ω) (fun s ↦ w s ω) (fun s ↦ v s ω) t) = 0 :=
  (noiseOnly_induction A C hS hSigmaW hSigmaV hunit hS_dare hshocks t).2.1

/-- Stationary error covariance `vecCov μ (noiseOnlyError ...) = Matrix.kalmanCovUpdate C S SigmaV`
at every time step. -/
theorem vecCov_noiseOnlyError {nx ny Ω Ωaux : Type*}
    [Fintype nx] [Fintype ny] [DecidableEq nx] [DecidableEq ny]
    [MeasurableSpace Ω] [MeasurableSpace Ωaux]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (A : Matrix nx nx ℝ) (C : Matrix ny nx ℝ)
    {S SigmaW : Matrix nx nx ℝ} {SigmaV : Matrix ny ny ℝ}
    (hS : S.PosSemidef) (hSigmaW : SigmaW.PosSemidef) (hSigmaV : SigmaV.PosSemidef)
    (hunit : IsUnit (Matrix.kalmanInnovationCov C S SigmaV))
    (hS_dare : Matrix.kalmanCovStep A C SigmaW SigmaV S = S)
    {aux : Ω → Ωaux} {x₀ : Ω → nx → ℝ} {w : ℕ → Ω → nx → ℝ} {v : ℕ → Ω → ny → ℝ}
    (hshocks : IsGaussianLQGShocks μ S SigmaW SigmaV aux x₀ w v) (t : ℕ) :
    vecCov μ (fun ω ↦ noiseOnlyError A C (Matrix.kalmanGain C S SigmaV)
      (x₀ ω) (fun s ↦ w s ω) (fun s ↦ v s ω) t) = Matrix.kalmanCovUpdate C S SigmaV :=
  (noiseOnly_induction A C hS hSigmaW hSigmaV hunit hS_dare hshocks t).2.2.2.1

/-- Statistical independence of the noise-only estimation error `noiseOnlyError` at time `t`
from the noise-only observation prefix `noiseOnlyOutputPrefix` up to time `t`. -/
theorem noiseOnlyError_indepFun_noiseOnlyOutputPrefix {nx ny Ω Ωaux : Type*}
    [Fintype nx] [Fintype ny] [DecidableEq nx] [DecidableEq ny]
    [MeasurableSpace Ω] [MeasurableSpace Ωaux]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (A : Matrix nx nx ℝ) (C : Matrix ny nx ℝ)
    {S SigmaW : Matrix nx nx ℝ} {SigmaV : Matrix ny ny ℝ}
    (hS : S.PosSemidef) (hSigmaW : SigmaW.PosSemidef) (hSigmaV : SigmaV.PosSemidef)
    (hunit : IsUnit (Matrix.kalmanInnovationCov C S SigmaV))
    (hS_dare : Matrix.kalmanCovStep A C SigmaW SigmaV S = S)
    {aux : Ω → Ωaux} {x₀ : Ω → nx → ℝ} {w : ℕ → Ω → nx → ℝ} {v : ℕ → Ω → ny → ℝ}
    (hshocks : IsGaussianLQGShocks μ S SigmaW SigmaV aux x₀ w v) (t : ℕ) :
    IndepFun
      (fun ω ↦ noiseOnlyError A C (Matrix.kalmanGain C S SigmaV)
        (x₀ ω) (fun s ↦ w s ω) (fun s ↦ v s ω) t)
      (fun ω ↦ noiseOnlyOutputPrefix A C (x₀ ω) (fun s ↦ w s ω) (fun s ↦ v s ω) t) μ :=
  (noiseOnly_induction A C hS hSigmaW hSigmaV hunit hS_dare hshocks t).2.2.2.2

/-- Joint independence of `noiseOnlyError` at time `t` from `(aux, noiseOnlyOutputPrefix ... t)`. -/
theorem noiseOnlyError_indepFun_aux_noiseOnlyOutputPrefix {nx ny Ω Ωaux : Type*}
    [Fintype nx] [Fintype ny] [DecidableEq nx] [DecidableEq ny]
    [MeasurableSpace Ω] [MeasurableSpace Ωaux]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (A : Matrix nx nx ℝ) (C : Matrix ny nx ℝ)
    {S SigmaW : Matrix nx nx ℝ} {SigmaV : Matrix ny ny ℝ}
    (hS : S.PosSemidef) (hSigmaW : SigmaW.PosSemidef) (hSigmaV : SigmaV.PosSemidef)
    (hunit : IsUnit (Matrix.kalmanInnovationCov C S SigmaV))
    (hS_dare : Matrix.kalmanCovStep A C SigmaW SigmaV S = S)
    {aux : Ω → Ωaux} {x₀ : Ω → nx → ℝ} {w : ℕ → Ω → nx → ℝ} {v : ℕ → Ω → ny → ℝ}
    (hshocks : IsGaussianLQGShocks μ S SigmaW SigmaV aux x₀ w v) (t : ℕ) :
    IndepFun
      (fun ω ↦ noiseOnlyError A C (Matrix.kalmanGain C S SigmaV)
        (x₀ ω) (fun s ↦ w s ω) (fun s ↦ v s ω) t)
      (fun ω ↦ (aux ω, noiseOnlyOutputPrefix A C (x₀ ω) (fun s ↦ w s ω) (fun s ↦ v s ω) t)) μ := by
  let F := Matrix.kalmanGain C S SigmaV
  have h12 := (noiseOnlyError_indepFun_noiseOnlyOutputPrefix A C hS hSigmaW hSigmaV hunit hS_dare
    hshocks t).symm
  have hm_y := measurable_noiseOnlyOutputPrefix A C hshocks.measurable_x₀ hshocks.measurable_w
    hshocks.measurable_v t
  have hm_e := measurable_noiseOnlyError A C F hshocks.measurable_x₀ hshocks.measurable_w
    hshocks.measurable_v t
  have hm_pair : Measurable (fun q : (nx → ℝ) × (ℕ → nx → ℝ) × (ℕ → ny → ℝ) ↦
      (noiseOnlyOutputPrefix A C q.1 q.2.1 q.2.2 t, noiseOnlyError A C F q.1 q.2.1 q.2.2 t)) :=
    (measurable_noiseOnlyOutputPrefix A C measurable_fst
      (fun s ↦ (measurable_pi_apply s).comp (measurable_fst.comp measurable_snd))
      (fun s ↦ (measurable_pi_apply s).comp (measurable_snd.comp measurable_snd)) t).prodMk
      (measurable_noiseOnlyError A C F measurable_fst
        (fun s ↦ (measurable_pi_apply s).comp (measurable_fst.comp measurable_snd))
        (fun s ↦ (measurable_pi_apply s).comp (measurable_snd.comp measurable_snd)) t)
  have h12Y := hshocks.indep_aux.symm.comp hm_pair measurable_id
  exact (indepFun_prod_of_indepFun hm_y hm_e hshocks.measurable_aux h12 h12Y).symm.comp
    measurable_id measurable_swap

/-- Zero mean of the stationary noise-only Kalman innovation `noiseOnlyInnov` at every step `t`. -/
theorem vecMean_noiseOnlyInnov {nx ny Ω Ωaux : Type*}
    [Fintype nx] [Fintype ny] [DecidableEq nx] [DecidableEq ny]
    [MeasurableSpace Ω] [MeasurableSpace Ωaux]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (A : Matrix nx nx ℝ) (C : Matrix ny nx ℝ)
    {S SigmaW : Matrix nx nx ℝ} {SigmaV : Matrix ny ny ℝ}
    (hS : S.PosSemidef) (hSigmaW : SigmaW.PosSemidef) (hSigmaV : SigmaV.PosSemidef)
    (hunit : IsUnit (Matrix.kalmanInnovationCov C S SigmaV))
    (hS_dare : Matrix.kalmanCovStep A C SigmaW SigmaV S = S)
    {aux : Ω → Ωaux} {x₀ : Ω → nx → ℝ} {w : ℕ → Ω → nx → ℝ} {v : ℕ → Ω → ny → ℝ}
    (hshocks : IsGaussianLQGShocks μ S SigmaW SigmaV aux x₀ w v) (t : ℕ) :
    vecMean μ (fun ω ↦ noiseOnlyInnov A C (Matrix.kalmanGain C S SigmaV)
      (x₀ ω) (fun s ↦ w s ω) (fun s ↦ v s ω) t) = 0 := by
  let F := Matrix.kalmanGain C S SigmaV
  let Cz : Ω → ny → ℝ := fun ω ↦ C *ᵥ noiseOnlyPredErr A C F (x₀ ω) (fun s ↦ w s ω)
    (fun s ↦ v s ω) (t + 1)
  have h_eq : (fun ω ↦ noiseOnlyInnov A C F (x₀ ω) (fun s ↦ w s ω) (fun s ↦ v s ω) t) =
      fun ω ↦ F *ᵥ (Cz ω + v (t + 1) ω) := funext fun ω ↦ noiseOnlyInnov_eq_predErr A C F _ _ _ t
  have hx₀ := (moments_centered_gaussian hS hshocks.hasLaw_x₀).1
  have hw := fun k ↦ (moments_centered_gaussian hSigmaW (hshocks.hasLaw_w k)).1
  have hv_mom := moments_centered_gaussian hSigmaV (hshocks.hasLaw_v (t + 1))
  have hz_mem : ∀ i, MemLp (fun ω ↦ noiseOnlyPredErr A C F (x₀ ω) (fun s ↦ w s ω)
      (fun s ↦ v s ω) (t + 1) i) 2 μ := fun i ↦
    (memLp_mulVec A (memLp_noiseOnlyError A C F hx₀ hw (fun k ↦
      (moments_centered_gaussian hSigmaV (hshocks.hasLaw_v k)).1) t) i).add (hw t i)
  have hCz_mem := memLp_mulVec C hz_mem
  have hsum_int : ∀ j, Integrable (fun ω ↦ (Cz ω + v (t + 1) ω) j) μ := fun j ↦
    ((hCz_mem j).add (hv_mom.1 j)).integrable (by simp)
  have hz_m0 := (noiseOnly_induction A C hS hSigmaW hSigmaV hunit hS_dare hshocks (t + 1)).1
  rw [h_eq, vecMean_mulVec F (X := fun ω ↦ Cz ω + v (t + 1) ω) hsum_int,
    vecMean_add (fun j ↦ (hCz_mem j).integrable (by simp))
      (fun j ↦ (hv_mom.1 j).integrable (by simp)),
    vecMean_mulVec C fun i ↦ (hz_mem i).integrable (by simp), hz_m0, hv_mom.2.1]
  simp

/-- Stationary covariance `vecCov μ (noiseOnlyInnov ...) = kalmanInnovStateCov C SigmaV S`
at every step `t`. -/
theorem vecCov_noiseOnlyInnov {nx ny Ω Ωaux : Type*}
    [Fintype nx] [Fintype ny] [DecidableEq nx] [DecidableEq ny]
    [MeasurableSpace Ω] [MeasurableSpace Ωaux]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (A : Matrix nx nx ℝ) (C : Matrix ny nx ℝ)
    {S SigmaW : Matrix nx nx ℝ} {SigmaV : Matrix ny ny ℝ}
    (hS : S.PosSemidef) (hSigmaW : SigmaW.PosSemidef) (hSigmaV : SigmaV.PosSemidef)
    (hunit : IsUnit (Matrix.kalmanInnovationCov C S SigmaV))
    (hS_dare : Matrix.kalmanCovStep A C SigmaW SigmaV S = S)
    {aux : Ω → Ωaux} {x₀ : Ω → nx → ℝ} {w : ℕ → Ω → nx → ℝ} {v : ℕ → Ω → ny → ℝ}
    (hshocks : IsGaussianLQGShocks μ S SigmaW SigmaV aux x₀ w v) (t : ℕ) :
    vecCov μ (fun ω ↦ noiseOnlyInnov A C (Matrix.kalmanGain C S SigmaV)
      (x₀ ω) (fun s ↦ w s ω) (fun s ↦ v s ω) t) = kalmanInnovStateCov C SigmaV S := by
  let F := Matrix.kalmanGain C S SigmaV
  have h_eq : (fun ω ↦ noiseOnlyInnov A C F (x₀ ω) (fun s ↦ w s ω) (fun s ↦ v s ω) t) =
      fun ω ↦ (F * C) *ᵥ noiseOnlyPredErr A C F (x₀ ω) (fun s ↦ w s ω) (fun s ↦ v s ω) (t + 1) -
        (-F) *ᵥ v (t + 1) ω := by
    funext ω; rw [noiseOnlyInnov_eq_predErr, Matrix.mulVec_add, Matrix.neg_mulVec, sub_neg_eq_add,
      Matrix.mulVec_mulVec]
  have hx₀ := (moments_centered_gaussian hS hshocks.hasLaw_x₀).1
  have hw := fun k ↦ (moments_centered_gaussian hSigmaW (hshocks.hasLaw_w k)).1
  have hv_all := fun k ↦ (moments_centered_gaussian hSigmaV (hshocks.hasLaw_v k)).1
  have hv_mom := moments_centered_gaussian hSigmaV (hshocks.hasLaw_v (t + 1))
  have hz_mem : ∀ i, MemLp (fun ω ↦ noiseOnlyPredErr A C F (x₀ ω) (fun s ↦ w s ω)
      (fun s ↦ v s ω) (t + 1) i) 2 μ := fun i ↦
    (memLp_mulVec A (memLp_noiseOnlyError A C F hx₀ hw hv_all t) i).add (hw t i)
  have hz_vt1 := noiseOnlyPredErr_indepFun_v_succ A C F hshocks t
  have hcz := (noiseOnly_induction A C hS hSigmaW hSigmaV hunit hS_dare hshocks (t + 1)).2.2.1
  rw [h_eq, vecCov_mulVec_sub_mulVec_indep (F * C) (-F) hz_mem hv_mom.1 hz_vt1, hcz,
    hv_mom.2.2, Matrix.transpose_neg, Matrix.neg_mul, Matrix.mul_neg, Matrix.neg_mul, neg_neg,
    kalmanInnovStateCov_def, Matrix.kalmanInnovationCov_def, Matrix.mul_add, Matrix.add_mul]
  dsimp only [F]
  simp only [Matrix.transpose_mul, Matrix.mul_assoc]

/-- Statistical independence of `noiseOnlyInnov` at time `t` from
`(aux, noiseOnlyOutputPrefix ... t)`. -/
theorem noiseOnlyInnov_indepFun_aux_noiseOnlyOutputPrefix {nx ny Ω Ωaux : Type*}
    [Fintype nx] [Fintype ny] [DecidableEq nx] [DecidableEq ny]
    [MeasurableSpace Ω] [MeasurableSpace Ωaux]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (A : Matrix nx nx ℝ) (C : Matrix ny nx ℝ)
    {S SigmaW : Matrix nx nx ℝ} {SigmaV : Matrix ny ny ℝ}
    (hS : S.PosSemidef) (hSigmaW : SigmaW.PosSemidef) (hSigmaV : SigmaV.PosSemidef)
    (hunit : IsUnit (Matrix.kalmanInnovationCov C S SigmaV))
    (hS_dare : Matrix.kalmanCovStep A C SigmaW SigmaV S = S)
    {aux : Ω → Ωaux} {x₀ : Ω → nx → ℝ} {w : ℕ → Ω → nx → ℝ} {v : ℕ → Ω → ny → ℝ}
    (hshocks : IsGaussianLQGShocks μ S SigmaW SigmaV aux x₀ w v) (t : ℕ) :
    IndepFun
      (fun ω ↦ noiseOnlyInnov A C (Matrix.kalmanGain C S SigmaV)
        (x₀ ω) (fun s ↦ w s ω) (fun s ↦ v s ω) t)
      (fun ω ↦ (aux ω, noiseOnlyOutputPrefix A C (x₀ ω) (fun s ↦ w s ω) (fun s ↦ v s ω) t)) μ := by
  let F := Matrix.kalmanGain C S SigmaV
  have hgauss : HasGaussianLaw (fun ω ↦
      (fun i : nx ↦ noiseOnlyInnov A C F (x₀ ω) (fun s ↦ w s ω) (fun s ↦ v s ω) t i,
       fun p : Fin (t + 1) × ny ↦
        noiseOnlyOutputPrefix A C (x₀ ω) (fun s ↦ w s ω) (fun s ↦ v s ω) t p.1 p.2)) μ :=
    hasGaussianLaw_shockLinear hshocks (t + 1)
      (fun x w v ↦ (noiseOnlyInnov A C F x w v t,
        fun p : Fin (t + 1) × ny ↦ noiseOnlyOutputPrefix A C x w v t p.1 p.2))
      (fun x₁ x₂ w₁ w₂ v₁ v₂ ↦ by
        ext <;> simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply,
          noiseOnlyInnov_add, noiseOnlyOutputPrefix_apply, noiseOnlyOutput_add])
      (fun c x w v ↦ by
        ext <;> simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
          noiseOnlyInnov_smul, noiseOnlyOutputPrefix_apply, noiseOnlyOutput_smul])
      (fun x w₁ w₂ v₁ v₂ hw hv ↦ by
        ext i
        · exact congr_fun (noiseOnlyInnov_congr A C F x t
            (fun s hs ↦ hw s (Nat.lt_succ_of_le hs)) hv) i
        · exact congr_fun (congr_fun (noiseOnlyOutputPrefix_congr A C x t
            (fun s hs ↦ hw s (Nat.lt_succ_of_lt hs))
            (fun s hs ↦ hv s (Nat.le_succ_of_le hs))) i.1) i.2)
  have hx₀ := (moments_centered_gaussian hS hshocks.hasLaw_x₀).1
  have hw := fun k ↦ (moments_centered_gaussian hSigmaW (hshocks.hasLaw_w k)).1
  have hv := fun k ↦ (moments_centered_gaussian hSigmaV (hshocks.hasLaw_v k)).1
  have het_ind := noiseOnlyError_indepFun_noiseOnlyOutputPrefix A C hS hSigmaW hSigmaV hunit hS_dare
    hshocks t
  have hpref_wtvt := noiseOnlyOutputPrefix_indepFun_future A C hshocks t
  have het_m := memLp_noiseOnlyError A C F hx₀ hw hv t
  have hz1_m : ∀ a, MemLp (fun ω ↦ noiseOnlyPredErr A C F (x₀ ω) (fun s ↦ w s ω)
      (fun s ↦ v s ω) (t + 1) a) 2 μ := fun a ↦ (memLp_mulVec A het_m a).add (hw t a)
  have hcov_zero : ∀ (i : nx) (p : Fin (t + 1) × ny),
      cov[fun ω ↦ noiseOnlyInnov A C F (x₀ ω) (fun s ↦ w s ω) (fun s ↦ v s ω) t i,
          fun ω ↦ noiseOnlyOutputPrefix A C (x₀ ω) (fun s ↦ w s ω) (fun s ↦ v s ω) t p.1 p.2;
          μ] = 0 := by
    intro i ⟨s, j⟩
    have hy_sj := memLp_noiseOnlyOutput A C hx₀ hw hv s.1 j
    have h_et_y : ∀ a, cov[fun ω ↦ noiseOnlyError A C F (x₀ ω) (fun r ↦ w r ω)
        (fun r ↦ v r ω) t a, fun ω ↦ noiseOnlyOutput A C (x₀ ω) (fun r ↦ w r ω)
          (fun r ↦ v r ω) s.1 j; μ] = 0 := fun a ↦ by
      have hcomp := (het_ind.comp (measurable_pi_apply a)
        ((measurable_pi_apply j).comp (measurable_pi_apply s))).covariance_eq_zero
        (het_m a) (by simpa only [Function.comp_def, noiseOnlyOutputPrefix_apply] using hy_sj)
      simpa only [Function.comp_def, noiseOnlyOutputPrefix_apply] using hcomp
    have h_wt_y : ∀ a, cov[fun ω ↦ w t ω a, fun ω ↦ noiseOnlyOutput A C (x₀ ω)
        (fun r ↦ w r ω) (fun r ↦ v r ω) s.1 j; μ] = 0 := fun a ↦ by
      have hcomp := (hpref_wtvt.symm.comp ((measurable_pi_apply a).comp measurable_fst)
        ((measurable_pi_apply j).comp (measurable_pi_apply s))).covariance_eq_zero (hw t a)
        (by simpa only [Function.comp_def, noiseOnlyOutputPrefix_apply] using hy_sj)
      simpa only [Function.comp_def, noiseOnlyOutputPrefix_apply] using hcomp
    have h_vt1_y : ∀ b, cov[fun ω ↦ v (t + 1) ω b, fun ω ↦ noiseOnlyOutput A C (x₀ ω)
        (fun r ↦ w r ω) (fun r ↦ v r ω) s.1 j; μ] = 0 := fun b ↦ by
      have hcomp := (hpref_wtvt.symm.comp ((measurable_pi_apply b).comp measurable_snd)
        ((measurable_pi_apply j).comp (measurable_pi_apply s))).covariance_eq_zero
        (hv (t + 1) b)
        (by simpa only [Function.comp_def, noiseOnlyOutputPrefix_apply] using hy_sj)
      simpa only [Function.comp_def, noiseOnlyOutputPrefix_apply] using hcomp
    have h_zt1_y : ∀ a, cov[fun ω ↦ noiseOnlyPredErr A C F (x₀ ω) (fun r ↦ w r ω)
        (fun r ↦ v r ω) (t + 1) a, fun ω ↦ noiseOnlyOutput A C (x₀ ω) (fun r ↦ w r ω)
          (fun r ↦ v r ω) s.1 j; μ] = 0 := fun a ↦ by
      have hsum : (fun ω ↦ noiseOnlyPredErr A C F (x₀ ω) (fun r ↦ w r ω)
          (fun r ↦ v r ω) (t + 1) a) = (fun ω ↦ ∑ b, A a b * noiseOnlyError A C F (x₀ ω)
            (fun r ↦ w r ω) (fun r ↦ v r ω) t b) + fun ω ↦ w t ω a := rfl
      rw [hsum, covariance_add_left (memLp_finsetSum Finset.univ fun b _ ↦
        (het_m b).const_mul _) (hw t a) hy_sj,
        covariance_fun_sum_left (fun b ↦ (het_m b).const_mul _) hy_sj]
      rw [Finset.sum_eq_zero fun b _ ↦ by rw [covariance_const_mul_left, h_et_y b, mul_zero],
        h_wt_y a, zero_add]
    have h_nu : (fun ω ↦ noiseOnlyInnov A C F (x₀ ω) (fun r ↦ w r ω) (fun r ↦ v r ω) t i) =
        fun ω ↦ ∑ b : ny, F i b * ((C *ᵥ noiseOnlyPredErr A C F (x₀ ω) (fun r ↦ w r ω)
          (fun r ↦ v r ω) (t + 1)) b + v (t + 1) ω b) := by
      funext ω; rw [noiseOnlyInnov_eq_predErr]; rfl
    have h_term : ∀ b : ny, MemLp (fun ω ↦ F i b * ((C *ᵥ noiseOnlyPredErr A C F (x₀ ω)
        (fun r ↦ w r ω) (fun r ↦ v r ω) (t + 1)) b + v (t + 1) ω b)) 2 μ := fun b ↦
      ((memLp_mulVec C hz1_m b).add (hv (t + 1) b)).const_mul (F i b)
    simp only [noiseOnlyOutputPrefix_apply]
    rw [h_nu, covariance_fun_sum_left h_term hy_sj]
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    have hadd_f : (fun ω ↦ (C *ᵥ noiseOnlyPredErr A C F (x₀ ω) (fun r ↦ w r ω)
        (fun r ↦ v r ω) (t + 1)) b + v (t + 1) ω b) =
        (fun ω ↦ (C *ᵥ noiseOnlyPredErr A C F (x₀ ω) (fun r ↦ w r ω)
          (fun r ↦ v r ω) (t + 1)) b) + fun ω ↦ v (t + 1) ω b := rfl
    rw [covariance_const_mul_left, hadd_f, covariance_add_left (memLp_mulVec C hz1_m b)
      (hv (t + 1) b) hy_sj, h_vt1_y b, add_zero]
    have hCz : (fun ω ↦ (C *ᵥ noiseOnlyPredErr A C F (x₀ ω) (fun r ↦ w r ω)
        (fun r ↦ v r ω) (t + 1)) b) = fun ω ↦ ∑ a, C b a * noiseOnlyPredErr A C F (x₀ ω)
          (fun r ↦ w r ω) (fun r ↦ v r ω) (t + 1) a := rfl
    rw [hCz, covariance_fun_sum_left (fun a ↦ (hz1_m a).const_mul _) hy_sj]
    rw [Finset.sum_eq_zero fun a _ ↦ by rw [covariance_const_mul_left, h_zt1_y a, mul_zero],
      mul_zero]
  let ψ : (Fin (t + 1) × ny → ℝ) → Fin (t + 1) → ny → ℝ := fun f s j ↦ f (s, j)
  have hind_y : IndepFun
      (fun ω ↦ noiseOnlyInnov A C F (x₀ ω) (fun s ↦ w s ω) (fun s ↦ v s ω) t)
      (fun ω ↦ noiseOnlyOutputPrefix A C (x₀ ω) (fun s ↦ w s ω) (fun s ↦ v s ω) t) μ := by
    simpa only [Function.comp_def, id_eq, ψ] using
      (hgauss.indepFun_of_covariance_eval hcov_zero).comp measurable_id
        (measurable_pi_iff.mpr fun s ↦ measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (s, j))
  have hm_y := measurable_noiseOnlyOutputPrefix A C hshocks.measurable_x₀ hshocks.measurable_w
    hshocks.measurable_v t
  have hm_nu := measurable_noiseOnlyInnov A C F hshocks.measurable_x₀ hshocks.measurable_w
    hshocks.measurable_v t
  have hm_pair : Measurable (fun q : (nx → ℝ) × (ℕ → nx → ℝ) × (ℕ → ny → ℝ) ↦
      (noiseOnlyOutputPrefix A C q.1 q.2.1 q.2.2 t, noiseOnlyInnov A C F q.1 q.2.1 q.2.2 t)) :=
    (measurable_noiseOnlyOutputPrefix A C measurable_fst
      (fun s ↦ (measurable_pi_apply s).comp (measurable_fst.comp measurable_snd))
      (fun s ↦ (measurable_pi_apply s).comp (measurable_snd.comp measurable_snd)) t).prodMk
      (measurable_noiseOnlyInnov A C F measurable_fst
        (fun s ↦ (measurable_pi_apply s).comp (measurable_fst.comp measurable_snd))
        (fun s ↦ (measurable_pi_apply s).comp (measurable_snd.comp measurable_snd)) t)
  have h12Y := hshocks.indep_aux.symm.comp hm_pair measurable_id
  exact (indepFun_prod_of_indepFun hm_y hm_nu hshocks.measurable_aux hind_y.symm h12Y).symm.comp
    measurable_id measurable_swap

end KalmanFilterMoments

end Optimization
