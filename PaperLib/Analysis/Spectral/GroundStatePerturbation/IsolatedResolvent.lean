/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Spectral.GroundStatePerturbation.Basic

/-!
# Reduced Resolvent at an Isolated Simple Eigenvalue of a Self-Adjoint Operator

This module develops the reduced resolvent `LinearPMap.isolatedReducedResolvent` and the algebraic
predicate `LinearPMap.IsReducedResolventAt` for an arbitrary isolated (possibly interior) simple
eigenvalue `e₀ : ℝ` of a self-adjoint partial linear map `T : H →ₗ.[ℂ] H` on a complex Hilbert
space `H`, extending the ground-state reduced resolvent in
`PaperLib.Analysis.Spectral.GroundStatePerturbation.Basic` to two-sided spectral gaps and
general resolvent parameters `z : ℂ`.

## Main declarations

* `LinearPMap.HasIsolatedSpectralGapAt`,
  `LinearPMap.hasIsolatedSpectralGapAt_iff_realSpectrum_subset`,
  `LinearPMap.hasIsolatedSpectralGapAt_iff_ball_spectrum`: two-sided spectral isolation around `e₀`.
* `LinearPMap.IsSimpleEigenpair`, `LinearPMap.isSimpleEigenpair_iff_proj_singleton`: normalized
  simple eigenpairs and rank-one spectral projections.
* `LinearPMap.IsReducedResolventAt`, `LinearPMap.IsReducedResolventAt.unique`,
  `LinearPMap.IsReducedResolventAt.smul_inv`: algebraic characterization, uniqueness, and
  nonzero scalar rescaling of reduced resolvents.
* `LinearPMap.isolatedReducedResolventSymbol`, `LinearPMap.isolatedReducedResolvent`,
  `LinearPMap.norm_isolatedReducedResolvent_le`,
  `LinearPMap.isReducedResolventAt_isolatedReducedResolvent`: spectral-measure construction,
  adjoint and operator-norm bounds, and left/right inverse laws.
-/

public section

noncomputable section

open Complex MeasureTheory Filter Set Topology TauCeti
open scoped InnerProductSpace LinearPMap ENNReal NNReal

namespace LinearPMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

section Helpers

private lemma neg_I_im_ne_zero' : (-Complex.I).im ≠ 0 := by simp

private lemma clm_inner_symm' {B : H →L[ℂ] H} (hB : IsSelfAdjoint B) (x y : H) :
    ⟪B x, y⟫_ℂ = ⟪x, B y⟫_ℂ := hB.isSymmetric x y

private lemma ae_of_proj_compl_eq_zero' (P : ProjValMeasure ℝ H) {S : Set ℝ}
    (hS : MeasurableSet S) (h0 : P.proj Sᶜ hS.compl = 0) : ∀ᶠ r in P.ae, r ∈ S := by
  have h := (P.proj_eq_zero_iff_compl_mem_ae Sᶜ hS.compl).mp h0
  rwa [compl_compl] at h

private lemma norm_pvm_integral_le_of_ae' (P : ProjValMeasure ℝ H) (f : BoundedBorelFunction ℝ)
    {B : ℝ} (hB : 0 ≤ B) (hbd : ∀ᶠ r in P.ae, ‖f r‖ ^ 2 ≤ B ^ 2) : ‖P.integral f‖ ≤ B := by
  refine ContinuousLinearMap.opNorm_le_bound _ hB fun x ↦
    (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hB (norm_nonneg x))).mp ?_
  rw [P.norm_sq_integral_apply]
  have hint : Integrable (fun r : ℝ ↦ ‖f r‖ ^ 2) (P.diag x) :=
    Integrable.of_bound (f.measurable.norm.pow_const 2).aestronglyMeasurable (‖f‖ ^ 2)
      (Eventually.of_forall fun r ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (f.norm_coe_le_norm r) 2)
  simpa [integral_const, smul_eq_mul, P.diag_real_univ, mul_comm, mul_pow] using
    integral_mono_ae hint (integrable_const (B ^ 2)) (P.ae_diag_of_ae x hbd)

private lemma isClosed_isolatedOutside (e₀ δ : ℝ) :
    _root_.IsClosed ({e₀} ∪ {r : ℝ | δ ≤ |r - e₀|}) :=
  isClosed_singleton.union <| isClosed_Ici.preimage (continuous_abs.comp (continuous_id.sub
    continuous_const))

end Helpers

/-! ### Two-sided isolated spectral gaps and simple eigenpairs -/

section GapAndEigenpair

/-- `T` has a **two-sided spectral gap** of radius `δ` around `e₀` if `T.realSpectrum` meets
the open interval `(e₀ - δ, e₀ + δ)` at most at `e₀`. -/
def HasIsolatedSpectralGapAt (T : H →ₗ.[ℂ] H) (hT : IsSelfAdjoint T) (e₀ δ : ℝ) : Prop :=
  (T.spectralPVM hT).proj ({e₀} ∪ {r : ℝ | δ ≤ |r - e₀|})ᶜ
    ((measurableSet_singleton e₀).union
      (isClosed_Ici.preimage (continuous_abs.comp (continuous_id.sub
        continuous_const))).measurableSet).compl = 0

theorem hasIsolatedSpectralGapAt_def (T : H →ₗ.[ℂ] H) (hT : IsSelfAdjoint T) (e₀ δ : ℝ) :
    T.HasIsolatedSpectralGapAt hT e₀ δ ↔
      (T.spectralPVM hT).proj ({e₀} ∪ {r : ℝ | δ ≤ |r - e₀|})ᶜ
        ((measurableSet_singleton e₀).union
          (isClosed_Ici.preimage (continuous_abs.comp (continuous_id.sub
            continuous_const))).measurableSet).compl = 0 :=
  Iff.rfl

/-- Real-spectrum characterization of `LinearPMap.HasIsolatedSpectralGapAt`. -/
@[simp, grind =]
theorem hasIsolatedSpectralGapAt_iff_realSpectrum_subset {T : H →ₗ.[ℂ] H}
    (hT : IsSelfAdjoint T) (e₀ δ : ℝ) :
    T.HasIsolatedSpectralGapAt hT e₀ δ ↔ T.realSpectrum ⊆ {e₀} ∪ {r : ℝ | δ ≤ |r - e₀|} := by
  have hU : IsOpen ({e₀} ∪ {r : ℝ | δ ≤ |r - e₀|})ᶜ := (isClosed_isolatedOutside e₀ δ).isOpen_compl
  rw [hasIsolatedSpectralGapAt_def, spectralPVM_proj_isOpen_eq_zero_iff hT hU]
  exact Set.disjoint_compl_left_iff_subset

/-- Monotonicity of two-sided spectral gaps in the gap parameter `δ`. -/
theorem HasIsolatedSpectralGapAt.mono {T : H →ₗ.[ℂ] H} {hT : IsSelfAdjoint T} {e₀ δ₁ δ₂ : ℝ}
    (h : T.HasIsolatedSpectralGapAt hT e₀ δ₁) (hle : δ₂ ≤ δ₁) :
    T.HasIsolatedSpectralGapAt hT e₀ δ₂ := by
  rw [hasIsolatedSpectralGapAt_iff_realSpectrum_subset] at h ⊢
  intro r hr
  rcases h hr with rfl | hge
  · exact Or.inl rfl
  · exact Or.inr (hle.trans hge)

/-- Almost-everywhere spectral membership under a two-sided spectral gap. -/
theorem HasIsolatedSpectralGapAt.ae_mem {T : H →ₗ.[ℂ] H} {hT : IsSelfAdjoint T} {e₀ δ : ℝ}
    (hgap : T.HasIsolatedSpectralGapAt hT e₀ δ) :
    ∀ᶠ r in (T.spectralPVM hT).ae, r = e₀ ∨ δ ≤ |r - e₀| :=
  ae_of_proj_compl_eq_zero' (T.spectralPVM hT) (isClosed_isolatedOutside e₀ δ).measurableSet hgap

/-- Every one-sided ground-state spectral gap implies a two-sided spectral gap of the same size. -/
theorem HasSpectralGapAt.hasIsolatedSpectralGapAt {T : H →ₗ.[ℂ] H} {hT : IsSelfAdjoint T}
    {e₀ Δ₀ : ℝ} (hgap : T.HasSpectralGapAt hT e₀ Δ₀) :
    T.HasIsolatedSpectralGapAt hT e₀ Δ₀ := by
  rw [hasIsolatedSpectralGapAt_iff_realSpectrum_subset]
  rw [hasSpectralGapAt_iff_realSpectrum_subset] at hgap
  intro r hr
  rcases hgap hr with rfl | hge
  · exact Or.inl rfl
  · refine Or.inr ?_
    change e₀ + Δ₀ ≤ r at hge
    calc
      Δ₀ ≤ r - e₀ := by linarith
      _ ≤ |r - e₀| := le_abs_self _

/-- Complex-ball spectrum equivalence for `HasIsolatedSpectralGapAt` at a real spectral point
`e₀` with `0 < δ`. -/
theorem hasIsolatedSpectralGapAt_iff_ball_spectrum {T : H →ₗ.[ℂ] H} (hT : IsSelfAdjoint T)
    {e₀ δ : ℝ} (hδ : 0 < δ) (he₀ : e₀ ∈ T.realSpectrum) :
    T.HasIsolatedSpectralGapAt hT e₀ δ ↔
      Metric.ball (e₀ : ℂ) δ ∩ T.spectrum = {(e₀ : ℂ)} := by
  rw [hasIsolatedSpectralGapAt_iff_realSpectrum_subset]
  constructor
  · intro hsub
    ext z
    simp only [Set.mem_inter_iff, Metric.mem_ball, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hzb, hzs⟩
      have him : z.im = 0 := hT.spectrum_subset_im_eq_zero hzs
      have hz_eq : ((z.re : ℝ) : ℂ) = z := Complex.ext rfl him.symm
      have hr : z.re ∈ T.realSpectrum := mem_realSpectrum_iff.mpr (hz_eq ▸ hzs)
      rcases hsub hr with hre | hge
      · rw [← hz_eq, hre]
      · exfalso
        change δ ≤ |z.re - e₀| at hge
        have hd : |z.re - e₀| < δ := by
          rw [Complex.dist_eq, ← hz_eq, ← Complex.ofReal_sub, Complex.norm_real,
            Real.norm_eq_abs] at hzb
          exact hzb
        linarith
    · rintro rfl
      exact ⟨Metric.mem_ball_self hδ, mem_realSpectrum_iff.mp he₀⟩
  · intro hball r hr
    by_cases hre : r = e₀
    · exact Or.inl hre
    · refine Or.inr ?_
      change δ ≤ |r - e₀|
      refine not_lt.mp fun hlt ↦ ?_
      have hmem : (r : ℂ) ∈ Metric.ball (e₀ : ℂ) δ ∩ T.spectrum := by
        refine ⟨?_, mem_realSpectrum_iff.mp hr⟩
        rw [Metric.mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real,
          Real.norm_eq_abs]
        exact hlt
      rw [hball, Set.mem_singleton_iff] at hmem
      exact hre (Complex.ofReal_injective hmem)

/-- `ψ₀ ∈ T.domain` is a **simple normalized eigenpair** of `T` for eigenvalue `e₀ : ℝ`. -/
def IsSimpleEigenpair (T : H →ₗ.[ℂ] H) (e₀ : ℝ) (ψ₀ : T.domain) : Prop :=
  ‖(ψ₀ : H)‖ = 1 ∧ T ψ₀ = (e₀ : ℂ) • (ψ₀ : H) ∧
    ∀ v : T.domain, T v = (e₀ : ℂ) • (v : H) → ∃ c : ℂ, (v : H) = c • (ψ₀ : H)

omit [CompleteSpace H] in
theorem isSimpleEigenpair_def (T : H →ₗ.[ℂ] H) (e₀ : ℝ) (ψ₀ : T.domain) :
    T.IsSimpleEigenpair e₀ ψ₀ ↔ ‖(ψ₀ : H)‖ = 1 ∧ T ψ₀ = (e₀ : ℂ) • (ψ₀ : H) ∧
      ∀ v : T.domain, T v = (e₀ : ℂ) • (v : H) → ∃ c : ℂ, (v : H) = c • (ψ₀ : H) :=
  Iff.rfl

omit [CompleteSpace H] in
theorem IsSimpleEigenpair.norm_eq {T : H →ₗ.[ℂ] H} {e₀ : ℝ} {ψ₀ : T.domain}
    (hψ₀ : T.IsSimpleEigenpair e₀ ψ₀) : ‖(ψ₀ : H)‖ = 1 :=
  hψ₀.1

omit [CompleteSpace H] in
theorem IsSimpleEigenpair.apply_eq {T : H →ₗ.[ℂ] H} {e₀ : ℝ} {ψ₀ : T.domain}
    (hψ₀ : T.IsSimpleEigenpair e₀ ψ₀) : T ψ₀ = (e₀ : ℂ) • (ψ₀ : H) :=
  hψ₀.2.1

omit [CompleteSpace H] in
theorem IsSimpleEigenpair.eq_smul_of_apply_eq {T : H →ₗ.[ℂ] H} {e₀ : ℝ} {ψ₀ : T.domain}
    (hψ₀ : T.IsSimpleEigenpair e₀ ψ₀) {v : T.domain} (hv : T v = (e₀ : ℂ) • (v : H)) :
    ∃ c : ℂ, (v : H) = c • (ψ₀ : H) :=
  hψ₀.2.2 v hv

/-- Rank-one spectral-projection characterization of a simple normalized eigenpair at `e₀`. -/
theorem isSimpleEigenpair_iff_proj_singleton {T : H →ₗ.[ℂ] H} (hT : IsSelfAdjoint T)
    (e₀ : ℝ) (ψ₀ : T.domain) :
    T.IsSimpleEigenpair e₀ ψ₀ ↔ ‖(ψ₀ : H)‖ = 1 ∧
      ∀ x : H, (T.spectralPVM hT).proj {e₀} (measurableSet_singleton e₀) x =
        ⟪(ψ₀ : H), x⟫_ℂ • (ψ₀ : H) := by
  set P₀ := (T.spectralPVM hT).proj {e₀} (measurableSet_singleton e₀)
  constructor
  · rintro ⟨hψ1, hTψ, hsimp⟩
    refine ⟨hψ1, fun x ↦ ?_⟩
    obtain ⟨hx, hTPx⟩ := (spectralPVM_proj_singleton_eq_self_iff hT e₀ (P₀ x)).mp
      ((T.spectralPVM hT).proj_apply_proj _ _ x)
    obtain ⟨c, hc⟩ := hsimp ⟨P₀ x, hx⟩ hTPx
    dsimp only at hc
    have hPψ := (spectralPVM_proj_singleton_eq_self_iff hT e₀ (ψ₀ : H)).mpr ⟨ψ₀.2, hTψ⟩
    have h1 : ⟪(ψ₀ : H), P₀ x⟫_ℂ = c := by
      rw [hc, inner_smul_right, inner_self_eq_norm_sq_to_K, hψ1]
      simp
    exact hc.trans (by
      rw [← h1, ← clm_inner_symm' ((T.spectralPVM hT).isSelfAdjoint_proj _ _) (ψ₀ : H) x, hPψ])
  · rintro ⟨hψ1, hproj⟩
    have hPψ : P₀ (ψ₀ : H) = (ψ₀ : H) := by
      rw [hproj (ψ₀ : H), inner_self_eq_norm_sq_to_K, hψ1]
      simp
    obtain ⟨hdom, hTψ⟩ := (spectralPVM_proj_singleton_eq_self_iff hT e₀ (ψ₀ : H)).mp hPψ
    rw [show (⟨(ψ₀ : H), hdom⟩ : T.domain) = ψ₀ from Subtype.ext rfl] at hTψ
    exact ⟨hψ1, hTψ, fun v hv ↦ ⟨⟪(ψ₀ : H), (v : H)⟫_ℂ,
      ((spectralPVM_proj_singleton_eq_self_iff hT e₀ (v : H)).mpr ⟨v.2, hv⟩).symm.trans
        (hproj _)⟩⟩

omit [CompleteSpace H] in
/-- Every simple ground state is a simple eigenpair at `T.groundEnergy`. -/
theorem IsSimpleGroundState.isSimpleEigenpair {T : H →ₗ.[ℂ] H} {ψ₀ : T.domain}
    (hψ₀ : T.IsSimpleGroundState ψ₀) : T.IsSimpleEigenpair T.groundEnergy ψ₀ :=
  ⟨hψ₀.norm_eq, hψ₀.apply_eq, fun _ hv ↦ hψ₀.eq_smul_of_apply_eq hv⟩

end GapAndEigenpair

/-! ### Algebraic reduced resolvent predicate -/

section AlgebraicReducedResolvent

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Algebraic characterization of a **reduced resolvent** `R : E →L[ℂ] E` of `T : E →ₗ.[ℂ] E`
at spectral parameter `z : ℂ` relative to a complementary projection `P₀ : E →L[ℂ] E`:
`R` annihilates `P₀` on both sides, maps into `T.domain`, satisfies `(z • I - T) R = I - P₀`
on `E`, and satisfies `R (z • I - T) = I - P₀` on `T.domain`. -/
def IsReducedResolventAt (T : E →ₗ.[ℂ] E) (P₀ : E →L[ℂ] E) (z : ℂ) (R : E →L[ℂ] E) : Prop :=
  R.comp P₀ = 0 ∧ P₀.comp R = 0 ∧
    (∀ x : E, ∃ hx : R x ∈ T.domain, z • R x - T ⟨R x, hx⟩ = (1 - P₀) x) ∧
    (∀ u : T.domain, R (z • (u : E) - T u) = (1 - P₀) (u : E))

theorem isReducedResolventAt_def (T : E →ₗ.[ℂ] E) (P₀ : E →L[ℂ] E) (z : ℂ) (R : E →L[ℂ] E) :
    IsReducedResolventAt T P₀ z R ↔
      R.comp P₀ = 0 ∧ P₀.comp R = 0 ∧
        (∀ x : E, ∃ hx : R x ∈ T.domain, z • R x - T ⟨R x, hx⟩ = (1 - P₀) x) ∧
        (∀ u : T.domain, R (z • (u : E) - T u) = (1 - P₀) (u : E)) :=
  Iff.rfl

namespace IsReducedResolventAt

variable {T : E →ₗ.[ℂ] E} {P₀ R : E →L[ℂ] E} {z : ℂ}

theorem comp_proj (hR : IsReducedResolventAt T P₀ z R) : R.comp P₀ = 0 := hR.1

theorem proj_comp (hR : IsReducedResolventAt T P₀ z R) : P₀.comp R = 0 := hR.2.1

theorem comp_proj_apply (hR : IsReducedResolventAt T P₀ z R) (x : E) : R (P₀ x) = 0 := by
  simpa only [ContinuousLinearMap.comp_apply, _root_.zero_apply] using
    DFunLike.congr_fun hR.comp_proj x

theorem proj_comp_apply (hR : IsReducedResolventAt T P₀ z R) (x : E) : P₀ (R x) = 0 := by
  simpa only [ContinuousLinearMap.comp_apply, _root_.zero_apply] using
    DFunLike.congr_fun hR.proj_comp x

theorem mem_domain (hR : IsReducedResolventAt T P₀ z R) (x : E) : R x ∈ T.domain :=
  (hR.2.2.1 x).1

theorem smul_sub_apply (hR : IsReducedResolventAt T P₀ z R) (x : E) :
    z • R x - T ⟨R x, hR.mem_domain x⟩ = (1 - P₀) x :=
  (hR.2.2.1 x).2

theorem apply_smul_sub (hR : IsReducedResolventAt T P₀ z R) (u : T.domain) :
    R (z • (u : E) - T u) = (1 - P₀) (u : E) :=
  hR.2.2.2 u

/-- **Uniqueness of the reduced resolvent:** any two reduced resolvents for `(T, P₀, z)`
coincide. -/
theorem unique (hR : IsReducedResolventAt T P₀ z R) {R' : E →L[ℂ] E}
    (hR' : IsReducedResolventAt T P₀ z R') : R = R' := by
  ext x
  have h1 : R' ((1 - P₀) x) = (1 - P₀) (R x) := by
    rw [← hR.smul_sub_apply x]
    exact hR'.apply_smul_sub ⟨R x, hR.mem_domain x⟩
  have hRP0 : (1 - P₀) (R x) = R x := by
    rw [_root_.sub_apply, one_apply_eq_self, hR.proj_comp_apply, sub_zero]
  have hR'P0 : R' ((1 - P₀) x) = R' x := by
    rw [_root_.sub_apply, one_apply_eq_self, R'.map_sub, hR'.comp_proj_apply, sub_zero]
  exact (hR'P0 ▸ hRP0 ▸ h1).symm

/-- **Scalar rescaling of a reduced resolvent:** if `R` is a reduced resolvent of `T` at `z`,
then for any nonzero `α : ℂ`, `α • R` is a reduced resolvent of `α⁻¹ • T` at `α⁻¹ * z`. -/
theorem smul_inv (hR : IsReducedResolventAt T P₀ z R) {α : ℂ} (hα : α ≠ 0) :
    IsReducedResolventAt (α⁻¹ • T) P₀ (α⁻¹ * z) (α • R) := by
  have hdom : (α⁻¹ • T).domain = T.domain := LinearPMap.smul_domain α⁻¹ T
  refine ⟨by ext x; simp [hR.comp_proj_apply], by ext x; simp [hR.proj_comp_apply],
    fun x ↦ ?_, fun u ↦ ?_⟩
  · have hx_T : (α • R) x ∈ T.domain := T.domain.smul_mem α (hR.mem_domain x)
    have hx_dom : (α • R) x ∈ (α⁻¹ • T).domain := by rw [hdom]; exact hx_T
    refine ⟨hx_dom, ?_⟩
    have hT_smul : (α⁻¹ • T) ⟨(α • R) x, hx_dom⟩ = α⁻¹ • T ⟨(α • R) x, hx_T⟩ := rfl
    have hmk : (⟨(α • R) x, hx_T⟩ : T.domain) = α • ⟨R x, hR.mem_domain x⟩ := rfl
    have hlin : T ⟨(α • R) x, hx_T⟩ = α • T ⟨R x, hR.mem_domain x⟩ := by
      rw [hmk, T.map_smul]
    calc
      (α⁻¹ * z) • (α • R) x - (α⁻¹ • T) ⟨(α • R) x, hx_dom⟩
          = (α⁻¹ * z) • (α • R x) - α⁻¹ • (α • T ⟨R x, hR.mem_domain x⟩) := by
              rw [hT_smul, hlin]; rfl
      _ = (α⁻¹ * α) • (z • R x - T ⟨R x, hR.mem_domain x⟩) := by
              rw [smul_sub, ← smul_smul, ← smul_smul, ← smul_smul, smul_comm z α (R x)]
      _ = (1 - P₀) x := by
              rw [inv_mul_cancel₀ hα, one_smul, hR.smul_sub_apply]
  · have hu_dom : (u : E) ∈ T.domain := by rw [← hdom]; exact u.2
    have hT_u : (α⁻¹ • T) u = α⁻¹ • T ⟨(u : E), hu_dom⟩ := rfl
    have hsub : (α⁻¹ * z) • (u : E) - α⁻¹ • T ⟨(u : E), hu_dom⟩ =
        α⁻¹ • (z • (u : E) - T ⟨(u : E), hu_dom⟩) := by
      rw [smul_sub, ← smul_smul]
    calc
      (α • R) ((α⁻¹ * z) • (u : E) - (α⁻¹ • T) u)
          = α • R (α⁻¹ • (z • (u : E) - T ⟨(u : E), hu_dom⟩)) := by
              rw [hT_u, hsub]; rfl
      _ = (α * α⁻¹) • R (z • (u : E) - T ⟨(u : E), hu_dom⟩) := by
              rw [R.map_smul, ← smul_smul]
      _ = (1 - P₀) (u : E) := by
              rw [mul_inv_cancel₀ hα, one_smul, hR.apply_smul_sub ⟨(u : E), hu_dom⟩]

end IsReducedResolventAt

end AlgebraicReducedResolvent

/-! ### Spectral construction of `isolatedReducedResolvent` -/

section Construction

/-- Bounded Borel symbol for the reduced resolvent around an isolated eigenvalue `e₀` at complex
parameter `z`, cutting off `|r - e₀| < δ₀` and `‖z - r‖ < δ₁`. -/
def isolatedReducedResolventSymbol (e₀ δ₀ δ₁ : ℝ) (_hδ₀ : 0 < δ₀) (hδ₁ : 0 < δ₁)
    (z : ℂ) : BoundedBorelFunction ℝ :=
  BoundedBorelFunction.ofFunction
    (fun r : ℝ ↦ if |r - e₀| < δ₀ ∨ ‖z - (r : ℂ)‖ < δ₁ then (0 : ℂ) else (z - (r : ℂ))⁻¹)
    (measurable_const.ite
      ((measurableSet_lt (continuous_abs.measurable.comp (measurable_id.sub measurable_const))
          measurable_const).union
        (measurableSet_lt (measurable_const.sub Complex.continuous_ofReal.measurable).norm
          measurable_const))
      (measurable_const.sub Complex.continuous_ofReal.measurable).inv)
    ⟨δ₁⁻¹, inv_nonneg.mpr hδ₁.le, fun r ↦ by
      split_ifs with h
      · rw [norm_zero]; exact inv_nonneg.mpr hδ₁.le
      · push Not at h
        rw [norm_inv]
        exact inv_anti₀ hδ₁ h.2⟩

@[simp]
theorem isolatedReducedResolventSymbol_apply (e₀ δ₀ δ₁ : ℝ) (hδ₀ : 0 < δ₀) (hδ₁ : 0 < δ₁)
    (z : ℂ) (r : ℝ) :
    isolatedReducedResolventSymbol e₀ δ₀ δ₁ hδ₀ hδ₁ z r =
      if |r - e₀| < δ₀ ∨ ‖z - (r : ℂ)‖ < δ₁ then (0 : ℂ) else (z - (r : ℂ))⁻¹ :=
  BoundedBorelFunction.ofFunction_apply ..

/-- The **isolated-eigenvalue reduced resolvent** `(I - P₀)(z I - T)⁻¹(I - P₀)` of a self-adjoint
operator `T : H →ₗ.[ℂ] H` at an isolated eigenvalue `e₀ : ℝ` with isolation radius `δ₀` and
distance lower bound `δ₁` from `z` to `σ(T) \ {e₀}`. -/
def isolatedReducedResolvent (T : H →ₗ.[ℂ] H) (hT : IsSelfAdjoint T) (e₀ δ₀ δ₁ : ℝ)
    (z : ℂ) : H →L[ℂ] H :=
  if h : 0 < δ₀ ∧ 0 < δ₁ then
    (T.spectralPVM hT).integral (isolatedReducedResolventSymbol e₀ δ₀ δ₁ h.1 h.2 z)
  else 0

theorem isolatedReducedResolvent_def (T : H →ₗ.[ℂ] H) (hT : IsSelfAdjoint T) (e₀ δ₀ δ₁ : ℝ)
    (z : ℂ) :
    T.isolatedReducedResolvent hT e₀ δ₀ δ₁ z =
      if h : 0 < δ₀ ∧ 0 < δ₁ then
        (T.spectralPVM hT).integral (isolatedReducedResolventSymbol e₀ δ₀ δ₁ h.1 h.2 z)
      else 0 := by
  exact rfl

theorem isolatedReducedResolvent_of_pos {T : H →ₗ.[ℂ] H} (hT : IsSelfAdjoint T) {e₀ δ₀ δ₁ : ℝ}
    (hδ₀ : 0 < δ₀) (hδ₁ : 0 < δ₁) (z : ℂ) :
    T.isolatedReducedResolvent hT e₀ δ₀ δ₁ z =
      (T.spectralPVM hT).integral (isolatedReducedResolventSymbol e₀ δ₀ δ₁ hδ₀ hδ₁ z) := by
  rw [isolatedReducedResolvent_def]
  split_ifs with h
  · rfl
  · exact absurd ⟨hδ₀, hδ₁⟩ h

@[simp]
theorem isolatedReducedResolvent_of_not_pos {T : H →ₗ.[ℂ] H} (hT : IsSelfAdjoint T) {e₀ δ₀ δ₁ : ℝ}
    (h : ¬ (0 < δ₀ ∧ 0 < δ₁)) (z : ℂ) :
    T.isolatedReducedResolvent hT e₀ δ₀ δ₁ z = 0 := by
  rw [isolatedReducedResolvent_def]
  split_ifs
  rfl

/-- Taking the adjoint of `isolatedReducedResolvent` conjugates the spectral parameter `z`. -/
theorem adjoint_isolatedReducedResolvent {T : H →ₗ.[ℂ] H} (hT : IsSelfAdjoint T)
    (e₀ δ₀ δ₁ : ℝ) (z : ℂ) :
    (T.isolatedReducedResolvent hT e₀ δ₀ δ₁ z).adjoint =
      T.isolatedReducedResolvent hT e₀ δ₀ δ₁ (starRingEnd ℂ z) := by
  by_cases h : 0 < δ₀ ∧ 0 < δ₁
  · rw [isolatedReducedResolvent_of_pos hT h.1 h.2, isolatedReducedResolvent_of_pos hT h.1 h.2]
    change star ((T.spectralPVM hT).integral _) = _
    rw [← map_star]
    congr 1
    ext r
    rw [BoundedBorelFunction.star_apply, isolatedReducedResolventSymbol_apply,
      isolatedReducedResolventSymbol_apply]
    have hnorm : ‖starRingEnd ℂ z - (r : ℂ)‖ = ‖z - (r : ℂ)‖ := by
      calc
        ‖starRingEnd ℂ z - (r : ℂ)‖ = ‖starRingEnd ℂ (z - (r : ℂ))‖ := by
          simp [Complex.conj_ofReal]
        _ = ‖z - (r : ℂ)‖ := Complex.norm_conj _
    rw [hnorm]
    split_ifs
    · simp
    · simp [Complex.conj_ofReal]
  · simp [h]

/-- At real parameters `z` (`z.im = 0`), `isolatedReducedResolvent` is self-adjoint. -/
theorem isSelfAdjoint_isolatedReducedResolvent {T : H →ₗ.[ℂ] H} (hT : IsSelfAdjoint T)
    (e₀ δ₀ δ₁ : ℝ) {z : ℂ} (him : z.im = 0) :
    IsSelfAdjoint (T.isolatedReducedResolvent hT e₀ δ₀ δ₁ z) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff', adjoint_isolatedReducedResolvent,
    Complex.conj_eq_iff_im.mpr him]

@[simp]
theorem isolatedReducedResolvent_comp_proj_singleton {T : H →ₗ.[ℂ] H} (hT : IsSelfAdjoint T)
    (e₀ δ₀ δ₁ : ℝ) (z : ℂ) :
    (T.isolatedReducedResolvent hT e₀ δ₀ δ₁ z).comp
      ((T.spectralPVM hT).proj {e₀} (measurableSet_singleton e₀)) = 0 := by
  by_cases h : 0 < δ₀ ∧ 0 < δ₁
  · rw [isolatedReducedResolvent_of_pos hT h.1 h.2,
      ← (T.spectralPVM hT).integral_indicator (measurableSet_singleton e₀)]
    change (T.spectralPVM hT).integral _ * (T.spectralPVM hT).integral _ = 0
    rw [← map_mul, show isolatedReducedResolventSymbol e₀ δ₀ δ₁ h.1 h.2 z *
        BoundedBorelFunction.indicator {e₀} (measurableSet_singleton e₀) 1 = 0 by
      ext r
      rcases eq_or_ne r e₀ with rfl | hr
      · simp [isolatedReducedResolventSymbol_apply, h.1]
      · simp [hr]]
    simp
  · simp [h]

@[simp]
theorem proj_singleton_comp_isolatedReducedResolvent {T : H →ₗ.[ℂ] H} (hT : IsSelfAdjoint T)
    (e₀ δ₀ δ₁ : ℝ) (z : ℂ) :
    ((T.spectralPVM hT).proj {e₀} (measurableSet_singleton e₀)).comp
      (T.isolatedReducedResolvent hT e₀ δ₀ δ₁ z) = 0 := by
  ext x
  apply ext_inner_left ℂ
  intro y
  rw [ContinuousLinearMap.comp_apply, _root_.zero_apply, inner_zero_right,
    ← clm_inner_symm' ((T.spectralPVM hT).isSelfAdjoint_proj _ _)]
  have h1 : ⟪(T.spectralPVM hT).proj {e₀} (measurableSet_singleton e₀) y,
      T.isolatedReducedResolvent hT e₀ δ₀ δ₁ z x⟫_ℂ =
      ⟪(T.isolatedReducedResolvent hT e₀ δ₀ δ₁ z).adjoint
        ((T.spectralPVM hT).proj {e₀} (measurableSet_singleton e₀) y), x⟫_ℂ :=
    (ContinuousLinearMap.adjoint_inner_left _ _ _).symm
  rw [h1, adjoint_isolatedReducedResolvent, ← ContinuousLinearMap.comp_apply,
    isolatedReducedResolvent_comp_proj_singleton, _root_.zero_apply, inner_zero_left]

@[simp]
theorem isolatedReducedResolvent_proj_singleton_apply {T : H →ₗ.[ℂ] H} (hT : IsSelfAdjoint T)
    (e₀ δ₀ δ₁ : ℝ) (z : ℂ) (x : H) :
    T.isolatedReducedResolvent hT e₀ δ₀ δ₁ z
      ((T.spectralPVM hT).proj {e₀} (measurableSet_singleton e₀) x) = 0 := by
  simpa only [ContinuousLinearMap.comp_apply, _root_.zero_apply] using
    DFunLike.congr_fun (isolatedReducedResolvent_comp_proj_singleton hT e₀ δ₀ δ₁ z) x

@[simp]
theorem proj_singleton_isolatedReducedResolvent_apply {T : H →ₗ.[ℂ] H} (hT : IsSelfAdjoint T)
    (e₀ δ₀ δ₁ : ℝ) (z : ℂ) (x : H) :
    (T.spectralPVM hT).proj {e₀} (measurableSet_singleton e₀)
      (T.isolatedReducedResolvent hT e₀ δ₀ δ₁ z x) = 0 := by
  simpa only [ContinuousLinearMap.comp_apply, _root_.zero_apply] using
    DFunLike.congr_fun (proj_singleton_comp_isolatedReducedResolvent hT e₀ δ₀ δ₁ z) x

/-- Operator-norm bound `‖T.isolatedReducedResolvent hT e₀ δ₀ δ₁ z‖ ≤ δ₁⁻¹`. -/
theorem norm_isolatedReducedResolvent_le {T : H →ₗ.[ℂ] H} (hT : IsSelfAdjoint T)
    {e₀ δ₀ δ₁ : ℝ} (hδ₀ : 0 < δ₀) (hδ₁ : 0 < δ₁) (z : ℂ) :
    ‖T.isolatedReducedResolvent hT e₀ δ₀ δ₁ z‖ ≤ δ₁⁻¹ := by
  rw [isolatedReducedResolvent_of_pos hT hδ₀ hδ₁ z]
  refine norm_pvm_integral_le_of_ae' _ _ (inv_nonneg.mpr hδ₁.le) (Eventually.of_forall fun r ↦ ?_)
  set f := isolatedReducedResolventSymbol e₀ δ₀ δ₁ hδ₀ hδ₁ z
  have hle : ‖f r‖ ≤ δ₁⁻¹ := by
    dsimp [f]
    rw [isolatedReducedResolventSymbol_apply]
    split_ifs with h
    · rw [norm_zero]; exact inv_nonneg.mpr hδ₁.le
    · push Not at h; rw [norm_inv]; exact inv_anti₀ hδ₁ h.2
  exact pow_le_pow_left₀ (norm_nonneg _) hle 2

/-- Specialization of `norm_isolatedReducedResolvent_le` at the isolated eigenvalue `z = e₀` with
`δ₁ = δ₀`: `‖R₀(e₀)‖ ≤ δ₀⁻¹`. -/
theorem norm_isolatedReducedResolvent_self_le {T : H →ₗ.[ℂ] H} (hT : IsSelfAdjoint T)
    {e₀ δ₀ : ℝ} (hδ₀ : 0 < δ₀) :
    ‖T.isolatedReducedResolvent hT e₀ δ₀ δ₀ (e₀ : ℂ)‖ ≤ δ₀⁻¹ :=
  norm_isolatedReducedResolvent_le hT hδ₀ hδ₀ (e₀ : ℂ)

private lemma isolatedReducedResolvent_sub_smul_aux {T : H →ₗ.[ℂ] H} (hT : IsSelfAdjoint T)
    {e₀ δ₀ δ₁ : ℝ} (hδ₀ : 0 < δ₀) (hδ₁ : 0 < δ₁)
    (hgap : T.HasIsolatedSpectralGapAt hT e₀ δ₀)
    {z : ℂ} (hz : ∀ r ∈ T.realSpectrum, r ≠ e₀ → δ₁ ≤ ‖z - (r : ℂ)‖) (x : H) :
    ∃ hdom : T.isolatedReducedResolvent hT e₀ δ₀ δ₁ z x ∈ T.domain,
      z • T.isolatedReducedResolvent hT e₀ δ₀ δ₁ z x -
          T ⟨T.isolatedReducedResolvent hT e₀ δ₀ δ₁ z x, hdom⟩ =
        (1 - (T.spectralPVM hT).proj {e₀} (measurableSet_singleton e₀)) x := by
  set P := T.spectralPVM hT
  set P₀ := P.proj {e₀} (measurableSet_singleton e₀)
  set S : Set ℝ := {e₀} ∪ {r : ℝ | δ₀ ≤ |r - e₀| ∧ δ₁ ≤ ‖z - (r : ℂ)‖}
  have hS_closed : _root_.IsClosed S :=
    isClosed_singleton.union <|
      (isClosed_Ici.preimage (continuous_abs.comp (continuous_id.sub continuous_const))).inter
        (isClosed_Ici.preimage ((continuous_const.sub Complex.continuous_ofReal).norm))
  have hS_meas : MeasurableSet S := hS_closed.measurableSet
  have hsupp : P.proj Sᶜ hS_meas.compl = 0 := by
    rw [spectralPVM_proj_isOpen_eq_zero_iff hT hS_closed.isOpen_compl,
      Set.disjoint_compl_left_iff_subset]
    intro r hr
    rcases (hasIsolatedSpectralGapAt_iff_realSpectrum_subset hT e₀ δ₀).mp hgap hr with rfl | hge
    · exact Or.inl rfl
    · refine Or.inr ⟨hge, hz r hr fun h ↦ ?_⟩
      subst h
      change δ₀ ≤ |r - r| at hge
      rw [sub_self, abs_zero] at hge
      linarith
  set R := T.isolatedReducedResolvent hT e₀ δ₀ δ₁ z
  have hfactor : R = T.resolvent (-Complex.I) *
      (((-Complex.I - z) • R) + (1 - P₀)) := by
    dsimp only [R, P₀]
    rw [isolatedReducedResolvent_of_pos hT hδ₀ hδ₁ z,
      ← spectralPVM_resolvent hT neg_I_im_ne_zero']
    change P.integral _ =
      P.integral (LinearPMap.resolventSymbol (-Complex.I) neg_I_im_ne_zero') * _
    rw [show ((-Complex.I - z) • P.integral (isolatedReducedResolventSymbol e₀ δ₀ δ₁ hδ₀ hδ₁ z)) +
          (1 - P.proj {e₀} (measurableSet_singleton e₀)) =
        P.integral (((-Complex.I - z) • isolatedReducedResolventSymbol e₀ δ₀ δ₁ hδ₀ hδ₁ z) +
          (1 - BoundedBorelFunction.indicator {e₀} (measurableSet_singleton e₀) 1)) by
        simp [P.integral_indicator],
      ← map_mul]
    refine P.integral_congr_ae ((ae_of_proj_compl_eq_zero' P hS_meas hsupp).mono fun r hr ↦ ?_)
    have hne : -Complex.I - (r : ℂ) ≠ 0 := fun h0 ↦ by
      have := congrArg Complex.im h0
      simp at this
    rcases hr with rfl | ⟨hge₀, hge₁⟩
    · simp [isolatedReducedResolventSymbol_apply, hδ₀]
    · have hnot0 : r ≠ e₀ := fun h ↦ by
        subst h
        change δ₀ ≤ |r - r| at hge₀
        rw [sub_self, abs_zero] at hge₀
        linarith
      have hcond : ¬ (|r - e₀| < δ₀ ∨ ‖z - (r : ℂ)‖ < δ₁) := by
        push Not
        exact ⟨hge₀, hge₁⟩
      have hzr_ne : z - (r : ℂ) ≠ 0 := fun h0 ↦ by
        rw [h0, norm_zero] at hge₁
        linarith
      simp only [BoundedBorelFunction.mul_apply, BoundedBorelFunction.add_apply,
        BoundedBorelFunction.smul_apply, BoundedBorelFunction.sub_apply,
        BoundedBorelFunction.one_apply, BoundedBorelFunction.indicator_apply,
        Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hnot0),
        LinearPMap.resolventSymbol_apply, isolatedReducedResolventSymbol_apply,
        hcond, ↓reduceIte]
      field_simp [hne, hzr_ne]
      ring
  set w : H := (((-Complex.I - z) • R) + (1 - P₀)) x
  have hRx : R x = T.resolvent (-Complex.I) w := by
    simpa [R, w] using DFunLike.congr_fun hfactor x
  refine ⟨hRx ▸ resolvent_mem_domain hT.neg_I_mem_resolventSet w, ?_⟩
  rw [show (⟨R x, _⟩ : T.domain) = ⟨T.resolvent (-Complex.I) w,
    resolvent_mem_domain hT.neg_I_mem_resolventSet w⟩ from Subtype.ext hRx,
    apply_resolvent hT.neg_I_mem_resolventSet w, ← hRx]
  simp only [w, _root_.add_apply, _root_.sub_apply, _root_.smul_apply, one_apply_eq_self]
  module

/-- Under `HasIsolatedSpectralGapAt` and distance `δ₁` from `z` to `T.realSpectrum \ {e₀}`,
`T.isolatedReducedResolvent` maps into `T.domain`. -/
theorem isolatedReducedResolvent_mem_domain {T : H →ₗ.[ℂ] H} (hT : IsSelfAdjoint T)
    {e₀ δ₀ δ₁ : ℝ} (hδ₀ : 0 < δ₀) (hδ₁ : 0 < δ₁)
    (hgap : T.HasIsolatedSpectralGapAt hT e₀ δ₀)
    {z : ℂ} (hz : ∀ r ∈ T.realSpectrum, r ≠ e₀ → δ₁ ≤ ‖z - (r : ℂ)‖) (x : H) :
    T.isolatedReducedResolvent hT e₀ δ₀ δ₁ z x ∈ T.domain :=
  (isolatedReducedResolvent_sub_smul_aux hT hδ₀ hδ₁ hgap hz x).1

/-- Right inverse law `(z • I - T) (R₀(z) x) = (1 - P₀) x`. -/
theorem smul_sub_apply_isolatedReducedResolvent {T : H →ₗ.[ℂ] H} (hT : IsSelfAdjoint T)
    {e₀ δ₀ δ₁ : ℝ} (hδ₀ : 0 < δ₀) (hδ₁ : 0 < δ₁)
    (hgap : T.HasIsolatedSpectralGapAt hT e₀ δ₀)
    {z : ℂ} (hz : ∀ r ∈ T.realSpectrum, r ≠ e₀ → δ₁ ≤ ‖z - (r : ℂ)‖) (x : H) :
    z • T.isolatedReducedResolvent hT e₀ δ₀ δ₁ z x -
        T ⟨T.isolatedReducedResolvent hT e₀ δ₀ δ₁ z x,
          isolatedReducedResolvent_mem_domain hT hδ₀ hδ₁ hgap hz x⟩ =
      (1 - (T.spectralPVM hT).proj {e₀} (measurableSet_singleton e₀)) x :=
  (isolatedReducedResolvent_sub_smul_aux hT hδ₀ hδ₁ hgap hz x).2

/-- Left inverse law `R₀(z) (z • u - T u) = (1 - P₀) u` on `u ∈ T.domain`. -/
theorem isolatedReducedResolvent_smul_sub_apply {T : H →ₗ.[ℂ] H} (hT : IsSelfAdjoint T)
    {e₀ δ₀ δ₁ : ℝ} (hδ₀ : 0 < δ₀) (hδ₁ : 0 < δ₁)
    (hgap : T.HasIsolatedSpectralGapAt hT e₀ δ₀)
    {z : ℂ} (hz : ∀ r ∈ T.realSpectrum, r ≠ e₀ → δ₁ ≤ ‖z - (r : ℂ)‖) (u : T.domain) :
    T.isolatedReducedResolvent hT e₀ δ₀ δ₁ z (z • (u : H) - T u) =
      (1 - (T.spectralPVM hT).proj {e₀} (measurableSet_singleton e₀)) (u : H) := by
  set R := T.isolatedReducedResolvent hT e₀ δ₀ δ₁ z
  set R_adj := T.isolatedReducedResolvent hT e₀ δ₀ δ₁ (starRingEnd ℂ z)
  set P₀ := (T.spectralPVM hT).proj {e₀} (measurableSet_singleton e₀)
  have hconj : ∀ r ∈ T.realSpectrum, r ≠ e₀ → δ₁ ≤ ‖starRingEnd ℂ z - (r : ℂ)‖ := fun r hr hne ↦ by
    have hnorm : ‖starRingEnd ℂ z - (r : ℂ)‖ = ‖z - (r : ℂ)‖ := by
      calc
        ‖starRingEnd ℂ z - (r : ℂ)‖ = ‖starRingEnd ℂ (z - (r : ℂ))‖ := by
          simp [Complex.conj_ofReal]
        _ = ‖z - (r : ℂ)‖ := Complex.norm_conj _
    exact hnorm ▸ hz r hr hne
  refine ext_inner_left ℂ fun x ↦ ?_
  have hR_adj : R.adjoint = R_adj := adjoint_isolatedReducedResolvent hT e₀ δ₀ δ₁ z
  calc
    ⟪x, R (z • (u : H) - T u)⟫_ℂ
        = ⟪R_adj x, z • (u : H) - T u⟫_ℂ := by
            rw [← hR_adj, ContinuousLinearMap.adjoint_inner_left]
    _ = ⟪(starRingEnd ℂ z) • R_adj x -
          T ⟨R_adj x, isolatedReducedResolvent_mem_domain hT hδ₀ hδ₁ hgap hconj x⟩,
          (u : H)⟫_ℂ := by
            simp only [inner_sub_right, inner_sub_left, inner_smul_right, inner_smul_left,
              Complex.conj_conj]
            rw [hT.isFormalAdjoint ⟨R_adj x, _⟩ u]
    _ = ⟪(1 - P₀) x, (u : H)⟫_ℂ := by
            rw [smul_sub_apply_isolatedReducedResolvent hT hδ₀ hδ₁ hgap hconj x]
    _ = ⟪x, (1 - P₀) (u : H)⟫_ℂ := by
            exact clm_inner_symm' ((IsSelfAdjoint.one (R := H →L[ℂ] H)).sub
              ((T.spectralPVM hT).isSelfAdjoint_proj _ _)) x (u : H)

/-- Complete reduced-resolvent package `LinearPMap.IsReducedResolventAt` for
`T.isolatedReducedResolvent hT e₀ δ₀ δ₁ z`. -/
theorem isReducedResolventAt_isolatedReducedResolvent {T : H →ₗ.[ℂ] H} (hT : IsSelfAdjoint T)
    {e₀ δ₀ δ₁ : ℝ} (hδ₀ : 0 < δ₀) (hδ₁ : 0 < δ₁)
    (hgap : T.HasIsolatedSpectralGapAt hT e₀ δ₀)
    {z : ℂ} (hz : ∀ r ∈ T.realSpectrum, r ≠ e₀ → δ₁ ≤ ‖z - (r : ℂ)‖) :
    IsReducedResolventAt T ((T.spectralPVM hT).proj {e₀} (measurableSet_singleton e₀)) z
      (T.isolatedReducedResolvent hT e₀ δ₀ δ₁ z) :=
  ⟨isolatedReducedResolvent_comp_proj_singleton hT e₀ δ₀ δ₁ z,
   proj_singleton_comp_isolatedReducedResolvent hT e₀ δ₀ δ₁ z,
   fun x ↦ ⟨isolatedReducedResolvent_mem_domain hT hδ₀ hδ₁ hgap hz x,
     smul_sub_apply_isolatedReducedResolvent hT hδ₀ hδ₁ hgap hz x⟩,
   isolatedReducedResolvent_smul_sub_apply hT hδ₀ hδ₁ hgap hz⟩

/-- Specialization of `isReducedResolventAt_isolatedReducedResolvent` at `z = (e₀ : ℂ)` with
`δ₁ = δ₀`. -/
theorem isReducedResolventAt_isolatedReducedResolvent_self {T : H →ₗ.[ℂ] H} (hT : IsSelfAdjoint T)
    {e₀ δ₀ : ℝ} (hδ₀ : 0 < δ₀) (hgap : T.HasIsolatedSpectralGapAt hT e₀ δ₀) :
    IsReducedResolventAt T ((T.spectralPVM hT).proj {e₀} (measurableSet_singleton e₀)) (e₀ : ℂ)
      (T.isolatedReducedResolvent hT e₀ δ₀ δ₀ (e₀ : ℂ)) := by
  refine isReducedResolventAt_isolatedReducedResolvent hT hδ₀ hδ₀ hgap fun r hr hne ↦ ?_
  rcases (hasIsolatedSpectralGapAt_iff_realSpectrum_subset hT e₀ δ₀).mp hgap hr with rfl | hge
  · exact absurd rfl hne
  · change δ₀ ≤ |r - e₀| at hge
    simpa [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm] using hge

end Construction

end LinearPMap

end
