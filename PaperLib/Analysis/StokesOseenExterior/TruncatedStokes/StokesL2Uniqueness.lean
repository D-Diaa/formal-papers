module

public import PaperLib.Analysis.StokesOseenExterior.TruncatedStokes.DomainBridge
public import PaperLib.Analysis.StokesOseenExterior.TruncatedStokes.SobolevBridge
public import PaperLib.Analysis.StokesOseenExterior.TruncatedStokes.TruncatedCompactness

import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Constant-Pressure Elimination and $L^2$/$L^q$ Uniqueness for the Dirichlet Stokes Resolvent

On bounded truncated exterior $C^{1,1}$ domains $\Omega_R = \Omega \cap B(0, R)$, this module
establishes:

1. **Constant-pressure elimination** (`ae_eq_zero_of_hasWeakGradScalarOn_zero_of_isZeroMeanOn`),
   derived from `exists_poincare_wirtinger_truncatedDomain`;
2. **Weak $H^1_0(\Omega_R) \times L^2_0(\Omega_R)$ uniqueness** (`weak_stokes_resolvent_L2_unique`);
3. **Strong $L^2$ and $L^q$ ($q \ge 2$) uniqueness** for `IsDirichletStokesResolventOn`
   (`ae_eq_zero_of_isDirichletStokesResolventOn_L2`,
   `ae_eq_zero_of_isDirichletStokesResolventOn_of_ge_two`).
-/

public section

noncomputable section

namespace TauCeti.PDE

open Filter _root_.MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient
open scoped InnerProductSpace RealInnerProductSpace Topology

/-! ### Section 1: Elementary $L^2$ Helpers and Constant-Pressure Elimination -/

section ConstantElimination

private lemma ofReal_two : ENNReal.ofReal (2 : ℝ) = (2 : ℝ≥0∞) := by norm_num

private lemma isFiniteMeasure_truncatedDomain {Ω : Set Euclid3} {R : ℝ} :
    IsFiniteMeasure (volume.restrict (truncatedDomain Ω R)) :=
  isFiniteMeasure_restrict.mpr
    ((measure_mono (truncatedDomain_subset_ball Ω R)).trans_lt measure_ball_lt_top).ne

private lemma memLp_piLp_apply {ι : Type*} [Fintype ι] {μ : Measure Euclid3} {p : ℝ≥0∞}
    {f : Euclid3 → PiLp 2 (fun _ : ι ↦ ℂ)} (hf : MemLp f p μ) (i : ι) :
    MemLp (fun x ↦ f x i) p μ :=
  (PiLp.proj (p := 2) (𝕜 := ℂ) (fun _ : ι ↦ ℂ) i).comp_memLp' hf

private lemma lpNorm_mono_of_ae_le {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {μ : Measure Euclid3} {p : ℝ≥0∞} {f : Euclid3 → E} {g : Euclid3 → F}
    (hf : AEStronglyMeasurable f μ) (hg : MemLp g p μ) (hle : ∀ᵐ x ∂μ, ‖f x‖ ≤ ‖g x‖) :
    lpNorm f p μ ≤ lpNorm g p μ :=
  ENNReal.toReal_mono hg.eLpNorm_ne_top (eLpNorm_mono_ae hf hle)

private lemma isSmoothCompactSupportedOn_zero (D : Set Euclid3) :
    IsSmoothCompactSupportedOn D (fun _ : Euclid3 ↦ (0 : ℝ)) :=
  ⟨HasCompactSupport.zero, contDiff_const, by simp [tsupport]⟩

private lemma isSmoothCompactSupportedOn_neg {D : Set Euclid3} {φ : Euclid3 → ℝ}
    (hφ : IsSmoothCompactSupportedOn D φ) : IsSmoothCompactSupportedOn D (fun x ↦ -φ x) :=
  ⟨hφ.1.neg, hφ.2.1.neg, (tsupport_neg φ).subset.trans hφ.2.2⟩

private lemma memLp_real_smooth {D : Set Euclid3} {ψ : Euclid3 → ℝ}
    (hψ : IsSmoothCompactSupportedOn D ψ) : MemLp ψ 2 (volume.restrict D) := by
  have : IsFiniteMeasure (volume.restrict (tsupport ψ)) :=
    isFiniteMeasure_restrict.mpr hψ.1.isCompact.measure_lt_top.ne
  obtain ⟨B, hB⟩ := hψ.1.exists_bound_of_continuous hψ.2.1.continuous
  have hts : MemLp ψ 2 (volume.restrict (tsupport ψ)) :=
    MemLp.of_bound hψ.2.1.continuous.aestronglyMeasurable B (Eventually.of_forall hB)
  have hind : MemLp ((tsupport ψ).indicator ψ) 2 volume :=
    (memLp_indicator_iff_restrict (isClosed_tsupport ψ).measurableSet.nullMeasurableSet).mpr hts
  rw [Set.indicator_eq_self.mpr (subset_tsupport ψ)] at hind
  exact hind.restrict D

private lemma memLp_ofReal_smooth {D : Set Euclid3} {ψ : Euclid3 → ℝ}
    (hψ : IsSmoothCompactSupportedOn D ψ) :
    MemLp (fun x ↦ (ψ x : ℂ)) 2 (volume.restrict D) :=
  Complex.ofRealCLM.comp_memLp' (memLp_real_smooth hψ)

private lemma ae_eq_zero_of_lpNorm_eq_zero {μ : Measure Euclid3} {E : Type*}
    [NormedAddCommGroup E] {q : ℝ} (hq : 1 ≤ q) {f : Euclid3 → E}
    (hf : MemLp f (ENNReal.ofReal q) μ) (h0 : lpNorm f (ENNReal.ofReal q) μ = 0) :
    f =ᵐ[μ] 0 := by
  have hq0 : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr (by linarith)).ne'
  have he0 : eLpNorm f (ENNReal.ofReal q) μ = 0 := by
    rw [lpNorm] at h0
    rcases (ENNReal.toReal_eq_zero_iff _).mp h0 with hz | ht
    · exact hz
    · exact absurd ht hf.eLpNorm_ne_top
  exact (eLpNorm_eq_zero_iff hq0).mp he0

private lemma ae_eq_zero_of_forall_setIntegral_mul_test_eq_zero {D : Set Euclid3} (hD : IsOpen D)
    {f : Euclid3 → ℂ} (hf : LocallyIntegrableOn f D volume)
    (h : ∀ φ : Euclid3 → ℝ, IsSmoothCompactSupportedOn D φ →
      ∫ x in D, f x * (φ x : ℂ) = 0) :
    f =ᵐ[volume.restrict D] 0 := by
  have hae := hD.ae_eq_zero_of_integral_contDiff_smul_eq_zero hf fun φ hcd hcpt hts ↦ by
    have hsm : (fun x ↦ φ x • f x) = fun x ↦ f x * (φ x : ℂ) := by
      ext x; rw [Complex.real_smul, mul_comm]
    rw [hsm, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := D) fun x hx ↦ by
      rw [image_eq_zero_of_notMem_tsupport fun hmem ↦ hx (hts hmem), Complex.ofReal_zero,
        mul_zero]]
    exact h φ ⟨hcpt, hcd, hts⟩
  exact (ae_restrict_iff' hD.measurableSet).mpr hae

private lemma norm_setIntegral_mul_le_lpNorm {D : Set Euclid3} {f g : Euclid3 → ℂ}
    (hf : MemLp f 2 (volume.restrict D)) (hg : MemLp g 2 (volume.restrict D)) :
    ‖∫ x in D, f x * g x‖ ≤
      lpNorm f 2 (volume.restrict D) * lpNorm g 2 (volume.restrict D) := by
  calc ‖∫ x in D, f x * g x‖
      ≤ ∫ x in D, ‖f x‖ * ‖g x‖ :=
        (norm_integral_le_integral_norm _).trans_eq
          (integral_congr_ae (Eventually.of_forall fun x ↦ norm_mul _ _))
    _ ≤ ‖hf.norm.toLp fun x ↦ ‖f x‖‖ * ‖hg.norm.toLp fun x ↦ ‖g x‖‖ := by
        have h1 := norm_inner_le_norm (𝕜 := ℝ)
          (hf.norm.toLp fun x ↦ ‖f x‖) (hg.norm.toLp fun x ↦ ‖g x‖)
        have h2 : inner ℝ (hf.norm.toLp fun x ↦ ‖f x‖) (hg.norm.toLp fun x ↦ ‖g x‖) =
            ∫ x in D, ‖f x‖ * ‖g x‖ := by
          rw [L2.inner_def]
          refine integral_congr_ae ?_
          filter_upwards [hf.norm.coeFn_toLp, hg.norm.coeFn_toLp] with x hx hy
          rw [hx, hy, real_inner_eq_re_inner, RCLike.inner_apply, mul_comm]; simp
        rw [h2, Real.norm_of_nonneg (integral_nonneg fun _ ↦ by positivity)] at h1
        exact h1
    _ = lpNorm f 2 (volume.restrict D) * lpNorm g 2 (volume.restrict D) := by
        rw [Lp.norm_def, Lp.norm_def, lpNorm, lpNorm, eLpNorm_congr_ae hf.norm.coeFn_toLp,
          eLpNorm_congr_ae hg.norm.coeFn_toLp,
          eLpNorm_norm (hf := hf.aestronglyMeasurable),
          eLpNorm_norm (hf := hg.aestronglyMeasurable)]

private lemma hasWeakGradScalarOn_zero_of_setIntegral {D : Set Euclid3}
    {p : Euclid3 → ℂ} (hp : MemLp p (ENNReal.ofReal 2) (volume.restrict D))
    (hfin : IsFiniteMeasure (volume.restrict D))
    (htest : ∀ (k : Fin 3) (φ : Euclid3 → ℝ), IsSmoothCompactSupportedOn D φ →
      ∫ x in D, p x * (partialDerivReal k φ x : ℂ) = 0) :
    HasWeakGradScalarOn D p 0 := by
  intro k
  have hp2 : MemLp p 2 (volume.restrict D) := by rwa [ofReal_two] at hp
  have hint_p : IntegrableOn p D volume := hp2.integrable (by norm_num)
  have hpart (part : ℂ →L[ℝ] ℝ) :
      HasMultiIndexWeakDeriv D (unitMultiIndex k) (fun x ↦ part (p x)) 0 := by
    refine ⟨IntegrableOn.locallyIntegrableOn (part.integrable_comp hint_p),
      locallyIntegrableOn_zero, fun φ hφ ↦ ?_⟩
    have h1 := congrArg part (htest k φ hφ)
    have hint : Integrable (fun x ↦ p x * (partialDerivReal k φ x : ℂ)) (volume.restrict D) :=
      hp2.integrable_mul (memLp_ofReal_smooth (hφ.partialDerivReal k))
    rw [← part.integral_comp_comm hint, map_zero] at h1
    have h2 : ∀ x, part (p x * (partialDerivReal k φ x : ℂ)) =
        part (p x) * partialDerivReal k φ x := fun x ↦ by
      rw [mul_comm, ← Complex.real_smul, map_smul, smul_eq_mul, mul_comm]
    simp_rw [multiIndexPartialDeriv_unitMultiIndex, h2] at h1 ⊢
    simpa using h1
  exact ⟨hpart Complex.reCLM, hpart Complex.imCLM⟩

private lemma tendsto_sum_fin3 {f : Fin 3 → ℕ → ℂ} {L : Fin 3 → ℂ}
    (hf : ∀ j : Fin 3, Tendsto (f j) atTop (𝓝 (L j))) :
    Tendsto (fun n ↦ ∑ j : Fin 3, f j n) atTop (𝓝 (∑ j : Fin 3, L j)) := by
  simp only [Fin.sum_univ_three]
  exact ((hf 0).add (hf 1)).add (hf 2)

/-- **Constant-pressure elimination on $\Omega_R$**: any $p \in L^q(\Omega_R; \mathbb{C})$
($q \ge 1$) with zero weak gradient and zero mean on $\Omega_R$ vanishes a.e. on $\Omega_R$. -/
theorem ae_eq_zero_of_hasWeakGradScalarOn_zero_of_isZeroMeanOn {Ω : Set Euclid3} {R q : ℝ}
    (hΩ : IsExteriorCkHolderDomain 1 1 Ω) (hR : 0 < R) (hcompl : Ωᶜ ⊆ ball 0 R)
    (hq : 1 ≤ q) {p : Euclid3 → ℂ} (hgrad : HasWeakGradScalarOn (truncatedDomain Ω R) p 0)
    (hzm : IsZeroMeanOn (truncatedDomain Ω R) p)
    (hp : MemLp p (ENNReal.ofReal q) (volume.restrict (truncatedDomain Ω R))) :
    p =ᵐ[volume.restrict (truncatedDomain Ω R)] 0 := by
  obtain ⟨C, _, hPW⟩ := exists_poincare_wirtinger_truncatedDomain hΩ hR hcompl hq
  have hle := hPW p 0 hgrad hzm hp MemLp.zero
  have h0 : lpNorm (0 : Euclid3 → Vec3C) (ENNReal.ofReal q)
      (volume.restrict (truncatedDomain Ω R)) = 0 := by simp [lpNorm]
  rw [h0, mul_zero] at hle
  exact ae_eq_zero_of_lpNorm_eq_zero hq hp (le_antisymm hle ENNReal.toReal_nonneg)

end ConstantElimination

/-! ### Section 2: Energy Uniqueness of Weak and Strong Dirichlet Stokes Resolvents -/

section Uniqueness

private lemma tendsto_setIntegral_mul_of_lpNorm_two {D : Set Euclid3} {f : Euclid3 → ℂ}
    {g : ℕ → Euclid3 → ℂ} {g₀ : Euclid3 → ℂ}
    (hf : MemLp f (ENNReal.ofReal 2) (volume.restrict D))
    (hg : ∀ n, MemLp (g n) (ENNReal.ofReal 2) (volume.restrict D))
    (hg₀ : MemLp g₀ (ENNReal.ofReal 2) (volume.restrict D))
    (htend : Tendsto (fun n ↦ lpNorm (fun x ↦ g₀ x - g n x) (ENNReal.ofReal 2)
      (volume.restrict D)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ x in D, f x * g n x) atTop (𝓝 (∫ x in D, f x * g₀ x)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hf2 : MemLp f 2 (volume.restrict D) := by rwa [ofReal_two] at hf
  have hf_nn : 0 ≤ lpNorm f 2 (volume.restrict D) := ENNReal.toReal_nonneg
  have hnorm_pos : 0 < lpNorm f 2 (volume.restrict D) + 1 := by linarith
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htend)
    (ε / (lpNorm f 2 (volume.restrict D) + 1)) (div_pos hε hnorm_pos)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hgn2 : MemLp (g n) 2 (volume.restrict D) := by simpa only [ofReal_two] using hg n
  have hg₀2 : MemLp g₀ 2 (volume.restrict D) := by rwa [ofReal_two] at hg₀
  have hi0 : Integrable (fun x ↦ f x * g₀ x) (volume.restrict D) := hf2.integrable_mul hg₀2
  have hin : Integrable (fun x ↦ f x * g n x) (volume.restrict D) := hf2.integrable_mul hgn2
  have hsub : (∫ x in D, f x * g₀ x) - (∫ x in D, f x * g n x) =
      ∫ x in D, f x * (g₀ x - g n x) := by
    rw [← integral_sub hi0 hin]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by ring)
  rw [dist_comm, dist_eq_norm, hsub]
  have hcs := norm_setIntegral_mul_le_lpNorm hf2 (hg₀2.sub hgn2)
  have hlt := hN n hn
  have hd_nn : 0 ≤ lpNorm (fun x ↦ g₀ x - g n x) (ENNReal.ofReal 2) (volume.restrict D) :=
    ENNReal.toReal_nonneg
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hd_nn, ofReal_two] at hlt
  have hmul : lpNorm f 2 (volume.restrict D) *
      lpNorm (fun x ↦ g₀ x - g n x) 2 (volume.restrict D) <
      (lpNorm f 2 (volume.restrict D) + 1) * (ε / (lpNorm f 2 (volume.restrict D) + 1)) :=
    (mul_le_mul_of_nonneg_right (by linarith : lpNorm f 2 (volume.restrict D) ≤
      lpNorm f 2 (volume.restrict D) + 1) ENNReal.toReal_nonneg).trans_lt
      (mul_lt_mul_of_pos_left hlt hnorm_pos)
  rw [mul_div_cancel₀ _ hnorm_pos.ne'] at hmul
  exact hcs.trans_lt hmul

private lemma weak_stokes_complex_test_zero {D : Set Euclid3} {s : ℝ}
    {u : Euclid3 → Vec3C} {Du : Euclid3 → Mat3C} {pi : Euclid3 → ℂ}
    (hu : MemLp u (ENNReal.ofReal 2) (volume.restrict D))
    (hDu : MemLp Du (ENNReal.ofReal 2) (volume.restrict D))
    (hpi : MemLp pi (ENNReal.ofReal 2) (volume.restrict D))
    (hmom : ∀ (j : Fin 3) (φ : Euclid3 → ℝ), IsSmoothCompactSupportedOn D φ →
      ∫ x in D, ((Complex.I * (s : ℂ)) * u x j * (φ x : ℂ) +
        ∑ k : Fin 3, Du x (j, k) * (partialDerivReal k φ x : ℂ) -
        pi x * (partialDerivReal j φ x : ℂ)) = 0)
    {Ψ : Euclid3 → Vec3C} (hΨ : IsSmoothCompactVec3TestOn D Ψ) :
    ∫ x in D, (∑ j : Fin 3, (Complex.I * (s : ℂ)) * u x j * Ψ x j +
      ∑ j : Fin 3, ∑ k : Fin 3, Du x (j, k) * classicalGradVec3C Ψ x (j, k) -
      pi x * divOfGrad (classicalGradVec3C Ψ x)) = 0 := by
  have hu2 : MemLp u 2 (volume.restrict D) := by rwa [ofReal_two] at hu
  have hDu2 : MemLp Du 2 (volume.restrict D) := by rwa [ofReal_two] at hDu
  have hpi2 : MemLp pi 2 (volume.restrict D) := by rwa [ofReal_two] at hpi
  have hΨ_m := memLp_of_isSmoothCompactVec3TestOn_lp hΨ 2 (U := D)
  have hint_u (j : Fin 3) : Integrable (fun x ↦ (Complex.I * (s : ℂ)) * u x j * Ψ x j)
      (volume.restrict D) :=
    ((memLp_piLp_apply hu2 j).const_mul _).integrable_mul (memLp_piLp_apply hΨ_m.1 j)
  have hint_Du (j k : Fin 3) :
      Integrable (fun x ↦ Du x (j, k) * classicalGradVec3C Ψ x (j, k)) (volume.restrict D) :=
    (memLp_piLp_apply hDu2 (j, k)).integrable_mul (memLp_piLp_apply hΨ_m.2.1 (j, k))
  have hint_pi (j : Fin 3) :
      Integrable (fun x ↦ pi x * classicalGradVec3C Ψ x (j, j)) (volume.restrict D) :=
    hpi2.integrable_mul (memLp_piLp_apply hΨ_m.2.1 (j, j))
  have hcomp (j : Fin 3) : ∫ x in D, ((Complex.I * (s : ℂ)) * u x j * Ψ x j +
      ∑ k : Fin 3, Du x (j, k) * classicalGradVec3C Ψ x (j, k) -
      pi x * classicalGradVec3C Ψ x (j, j)) = 0 := by
    have hre := hmom j (fun x ↦ (Ψ x j).re) (hΨ j).1
    have him := hmom j (fun x ↦ (Ψ x j).im) (hΨ j).2
    have hsum : (∫ x in D, ((Complex.I * (s : ℂ)) * u x j * ((Ψ x j).re : ℂ) +
        ∑ k : Fin 3, Du x (j, k) * (partialDerivReal k (fun y ↦ (Ψ y j).re) x : ℂ) -
        pi x * (partialDerivReal j (fun y ↦ (Ψ y j).re) x : ℂ))) +
      Complex.I * (∫ x in D, ((Complex.I * (s : ℂ)) * u x j * ((Ψ x j).im : ℂ) +
        ∑ k : Fin 3, Du x (j, k) * (partialDerivReal k (fun y ↦ (Ψ y j).im) x : ℂ) -
        pi x * (partialDerivReal j (fun y ↦ (Ψ y j).im) x : ℂ))) = 0 := by
      rw [hre, him]; simp
    have hreal_int (φ : Euclid3 → ℝ) (hφ : IsSmoothCompactSupportedOn D φ) :
        Integrable (fun x ↦ (Complex.I * (s : ℂ)) * u x j * (φ x : ℂ) +
          ∑ k : Fin 3, Du x (j, k) * (partialDerivReal k φ x : ℂ) -
          pi x * (partialDerivReal j φ x : ℂ)) (volume.restrict D) :=
      ((((memLp_piLp_apply hu2 j).const_mul _).integrable_mul (memLp_ofReal_smooth hφ)).add
        (integrable_finsetSum Finset.univ fun k _ ↦
          (memLp_piLp_apply hDu2 (j, k)).integrable_mul
            (memLp_ofReal_smooth (hφ.partialDerivReal k)))).sub
        (hpi2.integrable_mul (memLp_ofReal_smooth (hφ.partialDerivReal j)))
    rw [← integral_const_mul, ← integral_add (hreal_int _ (hΨ j).1)
      ((hreal_int _ (hΨ j).2).const_mul Complex.I)] at hsum
    rw [← hsum]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    have hΨx : Ψ x j = ((Ψ x j).re : ℂ) + Complex.I * ((Ψ x j).im : ℂ) := by
      apply Complex.ext <;> simp
    have hgrad_x (k : Fin 3) : classicalGradVec3C Ψ x (j, k) =
        (partialDerivReal k (fun y ↦ (Ψ y j).re) x : ℂ) +
          Complex.I * (partialDerivReal k (fun y ↦ (Ψ y j).im) x : ℂ) := by
      rw [classicalGradVec3C_apply]
    dsimp only
    conv_lhs => rw [hΨx]
    rw [Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three,
      hgrad_x 0, hgrad_x 1, hgrad_x 2, hgrad_x j]
    ring
  have htot : ∑ j : Fin 3, ∫ x in D, ((Complex.I * (s : ℂ)) * u x j * Ψ x j +
      ∑ k : Fin 3, Du x (j, k) * classicalGradVec3C Ψ x (j, k) -
      pi x * classicalGradVec3C Ψ x (j, j)) = 0 := Finset.sum_eq_zero fun j _ ↦ hcomp j
  have hsum_int (j : Fin 3) : Integrable (fun x ↦ (Complex.I * (s : ℂ)) * u x j * Ψ x j +
      ∑ k : Fin 3, Du x (j, k) * classicalGradVec3C Ψ x (j, k) -
      pi x * classicalGradVec3C Ψ x (j, j)) (volume.restrict D) :=
    ((hint_u j).add (integrable_finsetSum Finset.univ fun k _ ↦ hint_Du j k)).sub (hint_pi j)
  rw [← integral_finsetSum Finset.univ fun j _ ↦ hsum_int j] at htot
  rw [← htot]
  exact integral_congr_ae (Eventually.of_forall fun x ↦ by
    simp only [divOfGrad_def, Fin.sum_univ_three]; ring)

private lemma weak_stokes_zero_forcing_ae_zero {Ω : Set Euclid3} {R s : ℝ}
    (hΩ : IsExteriorCkHolderDomain 1 1 Ω) (hR : 0 < R) (hcompl : Ωᶜ ⊆ ball 0 R)
    {u : Euclid3 → Vec3C} {Du : Euclid3 → Mat3C} {pi : Euclid3 → ℂ}
    (hgrad : HasWeakSpatialGradVec (truncatedDomain Ω R) u Du)
    (htrace : HasZeroDirichletTraceOn (truncatedDomain Ω R) 2 u Du)
    (hdiv : (fun x ↦ divOfGrad (Du x)) =ᵐ[volume.restrict (truncatedDomain Ω R)] 0)
    (hzm : IsZeroMeanOn (truncatedDomain Ω R) pi)
    (hu : MemLp u (ENNReal.ofReal 2) (volume.restrict (truncatedDomain Ω R)))
    (hDu : MemLp Du (ENNReal.ofReal 2) (volume.restrict (truncatedDomain Ω R)))
    (hpi : MemLp pi (ENNReal.ofReal 2) (volume.restrict (truncatedDomain Ω R)))
    (hmom : ∀ (j : Fin 3) (φ : Euclid3 → ℝ),
      IsSmoothCompactSupportedOn (truncatedDomain Ω R) φ →
      ∫ x in truncatedDomain Ω R, ((Complex.I * (s : ℂ)) * u x j * (φ x : ℂ) +
        ∑ k : Fin 3, Du x (j, k) * (partialDerivReal k φ x : ℂ) -
        pi x * (partialDerivReal j φ x : ℂ)) = 0) :
    let μ := volume.restrict (truncatedDomain Ω R)
    u =ᵐ[μ] 0 ∧ Du =ᵐ[μ] 0 ∧ pi =ᵐ[μ] 0 := by
  intro μ
  set ΩR := truncatedDomain Ω R
  have hopen : IsOpen ΩR := isOpen_truncatedDomain hΩ.isOpen R
  have hsub : ΩR ⊆ ball 0 R := truncatedDomain_subset_ball Ω R
  have hfin : IsFiniteMeasure μ := isFiniteMeasure_truncatedDomain
  obtain ⟨_, _, Φseq, hΦ, htend⟩ :=
    hasZeroDirichletTraceOn_approx_on_bounded hopen hR hsub htrace
  have htend_u : Tendsto (fun n ↦ lpNorm (fun x ↦ u x - Φseq n x) (ENNReal.ofReal 2) μ)
      atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ ENNReal.toReal_nonneg)
      (fun _ ↦ le_add_of_nonneg_right ENNReal.toReal_nonneg) htend
  have htend_Du : Tendsto (fun n ↦ lpNorm (fun x ↦ Du x - classicalGradVec3C (Φseq n) x)
      (ENNReal.ofReal 2) μ) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ ENNReal.toReal_nonneg)
      (fun _ ↦ le_add_of_nonneg_left ENNReal.toReal_nonneg) htend
  let Ψseq (n : ℕ) (x : Euclid3) : Vec3C :=
    WithLp.toLp 2 fun j : Fin 3 ↦ starRingEnd ℂ (Φseq n x j)
  have hΨ (n : ℕ) : IsSmoothCompactVec3TestOn ΩR (Ψseq n) := fun j ↦
    ⟨by simpa [Ψseq] using (hΦ n j).1,
     by simpa [Ψseq] using isSmoothCompactSupportedOn_neg (hΦ n j).2⟩
  have hgrad_Ψ (n : ℕ) (x : Euclid3) (j k : Fin 3) :
      classicalGradVec3C (Ψseq n) x (j, k) =
        starRingEnd ℂ (classicalGradVec3C (Φseq n) x (j, k)) := by
    have hre : (fun y ↦ (Ψseq n y j).re) = fun y ↦ (Φseq n y j).re := by ext y; simp [Ψseq]
    have him : (fun y ↦ (Ψseq n y j).im) = fun y ↦ -((Φseq n y j).im) := by
      ext y; simp [Ψseq]
    apply Complex.ext <;> simp [classicalGradVec3C_apply, hre, him, partialDerivReal_apply]
  have hconj_m {f : Euclid3 → ℂ} (hf : MemLp f (ENNReal.ofReal 2) μ) :
      MemLp (fun x ↦ starRingEnd ℂ (f x)) (ENNReal.ofReal 2) μ :=
    Complex.conjCLE.toContinuousLinearMap.comp_memLp' hf
  have hlim_u (j : Fin 3) :
      Tendsto (fun n ↦ ∫ x in ΩR, ((Complex.I * (s : ℂ)) * u x j) * Ψseq n x j) atTop
        (𝓝 (∫ x in ΩR, ((Complex.I * (s : ℂ)) * u x j) * starRingEnd ℂ (u x j))) := by
    refine tendsto_setIntegral_mul_of_lpNorm_two ((memLp_piLp_apply hu j).const_mul _)
      (fun n ↦ hconj_m (memLp_piLp_apply (memLp_of_isSmoothCompactVec3TestOn_lp (hΦ n) _).1 j))
      (hconj_m (memLp_piLp_apply hu j)) ?_
    refine squeeze_zero (fun _ ↦ ENNReal.toReal_nonneg) (fun n ↦ ?_) htend_u
    exact lpNorm_mono_of_ae_le
      ((hconj_m (memLp_piLp_apply hu j)).sub (hconj_m (memLp_piLp_apply
        (memLp_of_isSmoothCompactVec3TestOn_lp (hΦ n) _).1 j))).aestronglyMeasurable
      (hu.sub (memLp_of_isSmoothCompactVec3TestOn_lp (hΦ n) _).1)
      (Eventually.of_forall fun x ↦ by
        simpa [Ψseq, ← map_sub, Complex.norm_conj] using PiLp.norm_apply_le (u x - Φseq n x) j)
  have hlim_grad {f : Euclid3 → ℂ} (hf : MemLp f (ENNReal.ofReal 2) μ) (j k : Fin 3) :
      Tendsto (fun n ↦ ∫ x in ΩR, f x * classicalGradVec3C (Ψseq n) x (j, k))
        atTop (𝓝 (∫ x in ΩR, f x * starRingEnd ℂ (Du x (j, k)))) := by
    refine tendsto_setIntegral_mul_of_lpNorm_two hf
      (fun n ↦ memLp_piLp_apply (memLp_of_isSmoothCompactVec3TestOn_lp (hΨ n) _).2.1 (j, k))
      (hconj_m (memLp_piLp_apply hDu (j, k))) ?_
    refine squeeze_zero (fun _ ↦ ENNReal.toReal_nonneg) (fun n ↦ ?_) htend_Du
    exact lpNorm_mono_of_ae_le
      ((hconj_m (memLp_piLp_apply hDu (j, k))).sub
        (memLp_piLp_apply (memLp_of_isSmoothCompactVec3TestOn_lp (hΨ n) _).2.1
          (j, k))).aestronglyMeasurable
      (hDu.sub (memLp_of_isSmoothCompactVec3TestOn_lp (hΦ n) _).2.1)
      (Eventually.of_forall fun x ↦ by
        rw [hgrad_Ψ, ← map_sub, Complex.norm_conj]
        exact PiLp.norm_apply_le (Du x - classicalGradVec3C (Φseq n) x) (j, k))
  have hu2 : MemLp u 2 μ := by rwa [ofReal_two] at hu
  have hDu2 : MemLp Du 2 μ := by rwa [ofReal_two] at hDu
  have hpi2 : MemLp pi 2 μ := by rwa [ofReal_two] at hpi
  have hzero_n (n : ℕ) :
      (∑ j : Fin 3, ∫ x in ΩR, ((Complex.I * (s : ℂ)) * u x j) * Ψseq n x j) +
      (∑ j : Fin 3, ∑ k : Fin 3,
        ∫ x in ΩR, Du x (j, k) * classicalGradVec3C (Ψseq n) x (j, k)) -
      (∑ j : Fin 3, ∫ x in ΩR, pi x * classicalGradVec3C (Ψseq n) x (j, j)) = 0 := by
    have hΨm := memLp_of_isSmoothCompactVec3TestOn_lp (hΨ n) 2 (U := ΩR)
    have h1 (j : Fin 3) :
        Integrable (fun x ↦ ((Complex.I * (s : ℂ)) * u x j) * Ψseq n x j) μ :=
      ((memLp_piLp_apply hu2 j).const_mul _).integrable_mul (memLp_piLp_apply hΨm.1 j)
    have h2 (j k : Fin 3) :
        Integrable (fun x ↦ Du x (j, k) * classicalGradVec3C (Ψseq n) x (j, k)) μ :=
      (memLp_piLp_apply hDu2 (j, k)).integrable_mul (memLp_piLp_apply hΨm.2.1 (j, k))
    have h3 (j : Fin 3) :
        Integrable (fun x ↦ pi x * classicalGradVec3C (Ψseq n) x (j, j)) μ :=
      hpi2.integrable_mul (memLp_piLp_apply hΨm.2.1 (j, j))
    have h1s : Integrable (fun x ↦
        ∑ j : Fin 3, ((Complex.I * (s : ℂ)) * u x j) * Ψseq n x j) μ :=
      integrable_finsetSum Finset.univ fun j _ ↦ h1 j
    have h2s : Integrable (fun x ↦
        ∑ j : Fin 3, ∑ k : Fin 3, Du x (j, k) * classicalGradVec3C (Ψseq n) x (j, k)) μ :=
      integrable_finsetSum Finset.univ fun j _ ↦
        integrable_finsetSum Finset.univ fun k _ ↦ h2 j k
    have h3s : Integrable (fun x ↦
        ∑ j : Fin 3, pi x * classicalGradVec3C (Ψseq n) x (j, j)) μ :=
      integrable_finsetSum Finset.univ fun j _ ↦ h3 j
    have h12s : Integrable (fun x ↦
        (∑ j : Fin 3, ((Complex.I * (s : ℂ)) * u x j) * Ψseq n x j) +
        (∑ j : Fin 3, ∑ k : Fin 3, Du x (j, k) * classicalGradVec3C (Ψseq n) x (j, k))) μ :=
      h1s.add h2s
    have h2j (j : Fin 3) :
        ∑ k : Fin 3, ∫ x in ΩR, Du x (j, k) * classicalGradVec3C (Ψseq n) x (j, k) =
        ∫ x in ΩR, ∑ k : Fin 3, Du x (j, k) * classicalGradVec3C (Ψseq n) x (j, k) :=
      (integral_finsetSum Finset.univ fun k _ ↦ h2 j k).symm
    rw [← integral_finsetSum Finset.univ fun j _ ↦ h1 j]
    simp_rw [h2j]
    rw [← integral_finsetSum Finset.univ fun j _ ↦
        integrable_finsetSum Finset.univ fun k _ ↦ h2 j k,
      ← integral_finsetSum Finset.univ fun j _ ↦ h3 j,
      ← integral_add h1s h2s, ← integral_sub h12s h3s]
    exact (integral_congr_ae (Eventually.of_forall fun x ↦ by
      simp only [divOfGrad_def, Fin.sum_univ_three]; ring)).trans
      (weak_stokes_complex_test_zero hu hDu hpi hmom (hΨ n))
  have hlim_tot :
      (∑ j : Fin 3, ∫ x in ΩR, ((Complex.I * (s : ℂ)) * u x j) * starRingEnd ℂ (u x j)) +
      (∑ j : Fin 3, ∑ k : Fin 3, ∫ x in ΩR, Du x (j, k) * starRingEnd ℂ (Du x (j, k))) -
      (∑ j : Fin 3, ∫ x in ΩR, pi x * starRingEnd ℂ (Du x (j, j))) = 0 :=
    tendsto_nhds_unique
      (((tendsto_sum_fin3 hlim_u).add
        (tendsto_sum_fin3 fun j ↦ tendsto_sum_fin3 fun k ↦
          hlim_grad (memLp_piLp_apply hDu (j, k)) j k)).sub
        (tendsto_sum_fin3 fun j ↦ hlim_grad hpi j j))
      (tendsto_const_nhds.congr fun n ↦ (hzero_n n).symm)
  have hpi_div_zero : ∑ j : Fin 3, ∫ x in ΩR, pi x * starRingEnd ℂ (Du x (j, j)) = 0 := by
    have hi_pi (j : Fin 3) : Integrable (fun x ↦ pi x * starRingEnd ℂ (Du x (j, j))) μ :=
      hpi2.integrable_mul
        (Complex.conjCLE.toContinuousLinearMap.comp_memLp' (memLp_piLp_apply hDu2 (j, j)))
    rw [← integral_finsetSum Finset.univ fun j _ ↦ hi_pi j]
    refine integral_eq_zero_of_ae (hdiv.mono fun x hx ↦ ?_)
    have hstar : ∑ j : Fin 3, starRingEnd ℂ (Du x (j, j)) = 0 := by
      rw [← map_sum]; exact (congrArg (starRingEnd ℂ) hx).trans (map_zero _)
    dsimp only; rw [← Finset.mul_sum, hstar, mul_zero]; rfl
  rw [hpi_div_zero, sub_zero] at hlim_tot
  have hre_tot := congrArg Complex.re hlim_tot
  rw [Complex.zero_re, Complex.add_re] at hre_tot
  have hre_u_zero : (∑ j : Fin 3,
      ∫ x in ΩR, ((Complex.I * (s : ℂ)) * u x j) * starRingEnd ℂ (u x j)).re = 0 := by
    have hi_j (j : Fin 3) :
        Integrable (fun x ↦ ((Complex.I * (s : ℂ)) * u x j) * starRingEnd ℂ (u x j)) μ :=
      ((memLp_piLp_apply hu2 j).const_mul _).integrable_mul
        (Complex.conjCLE.toContinuousLinearMap.comp_memLp' (memLp_piLp_apply hu2 j))
    have hi : Integrable
        (fun x ↦ ∑ j : Fin 3, ((Complex.I * (s : ℂ)) * u x j) * starRingEnd ℂ (u x j)) μ :=
      integrable_finsetSum Finset.univ fun j _ ↦ hi_j j
    rw [← integral_finsetSum Finset.univ fun j _ ↦ hi_j j,
      ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hi]
    exact integral_eq_zero_of_ae (Eventually.of_forall fun x ↦ re_dot_imag_resolvent_self s (u x))
  rw [hre_u_zero, zero_add] at hre_tot
  have hDu_sq_zero : ∫ x in ΩR, ‖Du x‖ ^ 2 = 0 := by
    have hint_jk (j k : Fin 3) :
        Integrable (fun x ↦ Du x (j, k) * starRingEnd ℂ (Du x (j, k))) μ :=
      (memLp_piLp_apply hDu2 (j, k)).integrable_mul
        (Complex.conjCLE.toContinuousLinearMap.comp_memLp' (memLp_piLp_apply hDu2 (j, k)))
    have hsum_int : Integrable
        (fun x ↦ ∑ j : Fin 3, ∑ k : Fin 3, Du x (j, k) * starRingEnd ℂ (Du x (j, k))) μ :=
      integrable_finsetSum Finset.univ fun j _ ↦
        integrable_finsetSum Finset.univ fun k _ ↦ hint_jk j k
    have h1 : (∑ j : Fin 3, ∑ k : Fin 3,
        ∫ x in ΩR, Du x (j, k) * starRingEnd ℂ (Du x (j, k))).re =
        ∫ x in ΩR, ‖Du x‖ ^ 2 := by
      have hj_eq (j : Fin 3) :
          ∑ k : Fin 3, ∫ x in ΩR, Du x (j, k) * starRingEnd ℂ (Du x (j, k)) =
          ∫ x in ΩR, ∑ k : Fin 3, Du x (j, k) * starRingEnd ℂ (Du x (j, k)) :=
        (integral_finsetSum Finset.univ fun k _ ↦ hint_jk j k).symm
      simp_rw [hj_eq]
      rw [← integral_finsetSum Finset.univ fun j _ ↦
        integrable_finsetSum Finset.univ fun k _ ↦ hint_jk j k,
        ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hsum_int]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
      simp [Complex.mul_conj, Complex.sq_norm]
    exact h1.symm.trans hre_tot
  have hDu_zero : Du =ᵐ[μ] 0 := by
    have hnsq := Lp.integral_norm_sq_eq_norm_sq (hDu2.toLp Du)
    have heq : ∫ x in ΩR, ‖hDu2.toLp Du x‖ ^ 2 = ∫ x in ΩR, ‖Du x‖ ^ 2 :=
      integral_congr_ae (hDu2.coeFn_toLp.mono fun x hx ↦ by dsimp only; rw [hx])
    rw [heq, hDu_sq_zero] at hnsq
    have hn0 : ‖hDu2.toLp Du‖ = 0 := by nlinarith [norm_nonneg (hDu2.toLp Du)]
    have hlp0 : lpNorm Du (ENNReal.ofReal 2) μ = 0 := by
      rw [ofReal_two, lpNorm, ← eLpNorm_congr_ae hDu2.coeFn_toLp, ← Lp.norm_def, hn0]
    exact ae_eq_zero_of_lpNorm_eq_zero (by norm_num) hDu hlp0
  have hu_zero : u =ᵐ[μ] 0 := by
    have hpoin := poincare_zero_trace_of_subset_ball hopen hR hsub (by norm_num : (1 : ℝ) ≤ 2)
      hgrad htrace
    have hD0 : lpNorm Du (ENNReal.ofReal 2) μ = 0 := by
      rw [lpNorm, eLpNorm_congr_ae hDu_zero]; simp
    rw [hD0, mul_zero] at hpoin
    exact ae_eq_zero_of_lpNorm_eq_zero (by norm_num) hu (le_antisymm hpoin ENNReal.toReal_nonneg)
  have hpi_grad0 : HasWeakGradScalarOn ΩR pi 0 :=
    hasWeakGradScalarOn_zero_of_setIntegral hpi hfin fun j φ hφ ↦ by
      have hm := hmom j φ hφ
      have heq : (fun x ↦ (Complex.I * (s : ℂ)) * u x j * (φ x : ℂ) +
          ∑ k : Fin 3, Du x (j, k) * (partialDerivReal k φ x : ℂ) -
          pi x * (partialDerivReal j φ x : ℂ)) =ᵐ[μ]
          fun x ↦ -(pi x * (partialDerivReal j φ x : ℂ)) := by
        filter_upwards [hu_zero, hDu_zero] with x hux hDux; simp [hux, hDux]
      rw [integral_congr_ae heq, integral_neg, neg_eq_zero] at hm; exact hm
  exact ⟨hu_zero, hDu_zero,
    ae_eq_zero_of_hasWeakGradScalarOn_zero_of_isZeroMeanOn hΩ hR hcompl (by norm_num)
      hpi_grad0 hzm hpi⟩

/-- **Uniqueness of weak $H^1_0(\Omega_R) \times L^2_0(\Omega_R)$ Dirichlet Stokes resolvent
solutions**: two weak solutions for the same $(s, F)$ agree a.e. on $\Omega_R$. -/
theorem weak_stokes_resolvent_L2_unique {Ω : Set Euclid3} {R s : ℝ}
    (hΩ : IsExteriorCkHolderDomain 1 1 Ω) (hR : 0 < R) (hcompl : Ωᶜ ⊆ ball 0 R)
    {F u₁ u₂ : Euclid3 → Vec3C} {Du₁ Du₂ : Euclid3 → Mat3C}
    {pi₁ pi₂ : Euclid3 → ℂ}
    (hgrad₁ : HasWeakSpatialGradVec (truncatedDomain Ω R) u₁ Du₁)
    (hgrad₂ : HasWeakSpatialGradVec (truncatedDomain Ω R) u₂ Du₂)
    (htrace₁ : HasZeroDirichletTraceOn (truncatedDomain Ω R) 2 u₁ Du₁)
    (htrace₂ : HasZeroDirichletTraceOn (truncatedDomain Ω R) 2 u₂ Du₂)
    (hdiv₁ : (fun x ↦ divOfGrad (Du₁ x)) =ᵐ[volume.restrict (truncatedDomain Ω R)] 0)
    (hdiv₂ : (fun x ↦ divOfGrad (Du₂ x)) =ᵐ[volume.restrict (truncatedDomain Ω R)] 0)
    (hzm₁ : IsZeroMeanOn (truncatedDomain Ω R) pi₁)
    (hzm₂ : IsZeroMeanOn (truncatedDomain Ω R) pi₂)
    (hu₁ : MemLp u₁ (ENNReal.ofReal 2) (volume.restrict (truncatedDomain Ω R)))
    (hu₂ : MemLp u₂ (ENNReal.ofReal 2) (volume.restrict (truncatedDomain Ω R)))
    (hDu₁ : MemLp Du₁ (ENNReal.ofReal 2) (volume.restrict (truncatedDomain Ω R)))
    (hDu₂ : MemLp Du₂ (ENNReal.ofReal 2) (volume.restrict (truncatedDomain Ω R)))
    (hpi₁ : MemLp pi₁ (ENNReal.ofReal 2) (volume.restrict (truncatedDomain Ω R)))
    (hpi₂ : MemLp pi₂ (ENNReal.ofReal 2) (volume.restrict (truncatedDomain Ω R)))
    (hmom₁ : ∀ (j : Fin 3) (φ : Euclid3 → ℝ),
      IsSmoothCompactSupportedOn (truncatedDomain Ω R) φ →
      ∫ x in truncatedDomain Ω R, ((Complex.I * (s : ℂ)) * u₁ x j * (φ x : ℂ) +
        ∑ k : Fin 3, Du₁ x (j, k) * (partialDerivReal k φ x : ℂ) -
        pi₁ x * (partialDerivReal j φ x : ℂ)) =
      ∫ x in truncatedDomain Ω R, F x j * (φ x : ℂ))
    (hmom₂ : ∀ (j : Fin 3) (φ : Euclid3 → ℝ),
      IsSmoothCompactSupportedOn (truncatedDomain Ω R) φ →
      ∫ x in truncatedDomain Ω R, ((Complex.I * (s : ℂ)) * u₂ x j * (φ x : ℂ) +
        ∑ k : Fin 3, Du₂ x (j, k) * (partialDerivReal k φ x : ℂ) -
        pi₂ x * (partialDerivReal j φ x : ℂ)) =
      ∫ x in truncatedDomain Ω R, F x j * (φ x : ℂ)) :
    let μ := volume.restrict (truncatedDomain Ω R)
    u₁ =ᵐ[μ] u₂ ∧ Du₁ =ᵐ[μ] Du₂ ∧ pi₁ =ᵐ[μ] pi₂ := by
  intro μ
  set ΩR := truncatedDomain Ω R
  have hopen : IsOpen ΩR := isOpen_truncatedDomain hΩ.isOpen R
  have hsub : ΩR ⊆ ball 0 R := truncatedDomain_subset_ball Ω R
  have : Fact (1 ≤ ENNReal.ofReal 2) := ⟨by norm_num⟩
  have htrace_sub : HasZeroDirichletTraceOn ΩR 2 (u₁ - u₂) (Du₁ - Du₂) := by
    obtain ⟨_, _, hw₁⟩ := (hasZeroDirichletTraceOn_iff_w1p0_of_subset_ball hopen hR hsub
      (by norm_num) hgrad₁).mp htrace₁
    obtain ⟨_, _, hw₂⟩ := (hasZeroDirichletTraceOn_iff_w1p0_of_subset_ball hopen hR hsub
      (by norm_num) hgrad₂).mp htrace₂
    refine (hasZeroDirichletTraceOn_iff_w1p0_of_subset_ball hopen hR hsub (by norm_num)
      (hgrad₁.sub hgrad₂)).mpr ⟨hu₁.sub hu₂, hDu₁.sub hDu₂, fun j ↦ ?_⟩
    obtain ⟨⟨r₁, hr₁m, hr₁v, hr₁g⟩, ⟨i₁, hi₁m, hi₁v, hi₁g⟩⟩ := hw₁ j
    obtain ⟨⟨r₂, hr₂m, hr₂v, hr₂g⟩, ⟨i₂, hi₂m, hi₂v, hi₂g⟩⟩ := hw₂ j
    refine ⟨⟨r₁ - r₂, (w1p0Submodule volume ⟨ΩR, hopen⟩ (ENNReal.ofReal 2)).sub_mem hr₁m hr₂m,
        ?_, ?_⟩,
      ⟨i₁ - i₂, (w1p0Submodule volume ⟨ΩR, hopen⟩ (ENNReal.ofReal 2)).sub_mem hi₁m hi₂m,
        ?_, ?_⟩⟩
    · filter_upwards [W1p.value_sub_ae r₁ r₂, hr₁v, hr₂v] with x h0 h1 h2
      simp [h0, h1, h2]
    · have hg_sub : (W1p.gradient (r₁ - r₂) : Euclid3 → Euclid3) =ᵐ[μ]
          fun x ↦ W1p.gradient r₁ x - W1p.gradient r₂ x := by
        rw [W1p.gradient_sub]; exact Lp.coeFn_sub _ _
      filter_upwards [hg_sub, hr₁g, hr₂g] with x h0 h1 h2
      ext k; simp [h0, h1, h2]
    · filter_upwards [W1p.value_sub_ae i₁ i₂, hi₁v, hi₂v] with x h0 h1 h2
      simp [h0, h1, h2]
    · have hg_sub : (W1p.gradient (i₁ - i₂) : Euclid3 → Euclid3) =ᵐ[μ]
          fun x ↦ W1p.gradient i₁ x - W1p.gradient i₂ x := by
        rw [W1p.gradient_sub]; exact Lp.coeFn_sub _ _
      filter_upwards [hg_sub, hi₁g, hi₂g] with x h0 h1 h2
      ext k; simp [h0, h1, h2]
  have hdiv_sub : (fun x ↦ divOfGrad ((Du₁ - Du₂) x)) =ᵐ[μ] 0 := by
    filter_upwards [hdiv₁, hdiv₂] with x h1 h2
    simp only [Pi.zero_apply, Pi.sub_apply, divOfGrad_sub] at h1 h2 ⊢
    rw [h1, h2, sub_self]
  have hzm_sub : IsZeroMeanOn ΩR (pi₁ - pi₂) := ⟨hzm₁.1.sub hzm₂.1, by
    simp only [Pi.sub_apply]; rw [integral_sub hzm₁.1 hzm₂.1, hzm₁.2, hzm₂.2, sub_self]⟩
  have hmom_sub (j : Fin 3) (φ : Euclid3 → ℝ) (hφ : IsSmoothCompactSupportedOn ΩR φ) :
      ∫ x in ΩR, ((Complex.I * (s : ℂ)) * (u₁ - u₂) x j * (φ x : ℂ) +
        ∑ k : Fin 3, (Du₁ - Du₂) x (j, k) * (partialDerivReal k φ x : ℂ) -
        (pi₁ - pi₂) x * (partialDerivReal j φ x : ℂ)) = 0 := by
    have hint_sol {u : Euclid3 → Vec3C} {Du : Euclid3 → Mat3C} {pi : Euclid3 → ℂ}
        (hu : MemLp u (ENNReal.ofReal 2) μ) (hDu : MemLp Du (ENNReal.ofReal 2) μ)
        (hpi : MemLp pi (ENNReal.ofReal 2) μ) :
        Integrable (fun x ↦ (Complex.I * (s : ℂ)) * u x j * (φ x : ℂ) +
          ∑ k : Fin 3, Du x (j, k) * (partialDerivReal k φ x : ℂ) -
          pi x * (partialDerivReal j φ x : ℂ)) μ := by
      rw [ofReal_two] at hu hDu hpi
      exact ((((memLp_piLp_apply hu j).const_mul _).integrable_mul
          (memLp_ofReal_smooth hφ)).add
        (integrable_finsetSum Finset.univ fun k _ ↦
          (memLp_piLp_apply hDu (j, k)).integrable_mul
            (memLp_ofReal_smooth (hφ.partialDerivReal k)))).sub
        (hpi.integrable_mul (memLp_ofReal_smooth (hφ.partialDerivReal j)))
    have hsub_int := integral_sub (hint_sol hu₁ hDu₁ hpi₁) (hint_sol hu₂ hDu₂ hpi₂)
    rw [hmom₁ j φ hφ, hmom₂ j φ hφ, sub_self] at hsub_int
    rw [← hsub_int]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by
      simp only [Pi.sub_apply, PiLp.sub_apply, Fin.sum_univ_three]; ring)
  obtain ⟨hu0, hDu0, hpi0⟩ := weak_stokes_zero_forcing_ae_zero hΩ hR hcompl
    (hgrad₁.sub hgrad₂) htrace_sub hdiv_sub hzm_sub (hu₁.sub hu₂) (hDu₁.sub hDu₂)
    (hpi₁.sub hpi₂) hmom_sub
  exact ⟨hu0.mono fun x hx ↦ sub_eq_zero.mp hx, hDu0.mono fun x hx ↦ sub_eq_zero.mp hx,
    hpi0.mono fun x hx ↦ sub_eq_zero.mp hx⟩

/-- **Uniqueness of strong $L^2$ Dirichlet Stokes resolvent solutions on $\Omega_R$**: any
zero-forcing solution $(u, Du, D^2 u, \pi, D\pi) \in L^2(\Omega_R)$ with zero Dirichlet trace and
zero mean pressure vanishes a.e. on $\Omega_R$. -/
theorem ae_eq_zero_of_isDirichletStokesResolventOn_L2 {Ω : Set Euclid3} {R s : ℝ}
    (hΩ : IsExteriorCkHolderDomain 1 1 Ω) (hR : 0 < R) (hcompl : Ωᶜ ⊆ ball 0 R)
    {u : Euclid3 → Vec3C} {Du : Euclid3 → Mat3C} {D2u : Euclid3 → Hess3C}
    {pi : Euclid3 → ℂ} {Dpi : Euclid3 → Vec3C}
    (hsol : IsDirichletStokesResolventOn (truncatedDomain Ω R) 2 s 0 u Du D2u pi Dpi)
    (hzm : IsZeroMeanOn (truncatedDomain Ω R) pi)
    (hu : MemLp u (ENNReal.ofReal 2) (volume.restrict (truncatedDomain Ω R)))
    (hDu : MemLp Du (ENNReal.ofReal 2) (volume.restrict (truncatedDomain Ω R)))
    (hD2u : MemLp D2u (ENNReal.ofReal 2) (volume.restrict (truncatedDomain Ω R)))
    (hpi : MemLp pi (ENNReal.ofReal 2) (volume.restrict (truncatedDomain Ω R)))
    (hDpi : MemLp Dpi (ENNReal.ofReal 2) (volume.restrict (truncatedDomain Ω R))) :
    let μ := volume.restrict (truncatedDomain Ω R)
    u =ᵐ[μ] 0 ∧ Du =ᵐ[μ] 0 ∧ D2u =ᵐ[μ] 0 ∧ pi =ᵐ[μ] 0 ∧ Dpi =ᵐ[μ] 0 := by
  intro μ
  set ΩR := truncatedDomain Ω R
  have hopen : IsOpen ΩR := isOpen_truncatedDomain hΩ.isOpen R
  have : IsFiniteMeasure μ := isFiniteMeasure_truncatedDomain
  rcases hsol with ⟨hdist, htrace, hhess, hpgrad⟩
  have hu2 : MemLp u 2 μ := by rwa [ofReal_two] at hu
  have hDu2 : MemLp Du 2 μ := by rwa [ofReal_two] at hDu
  have hpi2 : MemLp pi 2 μ := by rwa [ofReal_two] at hpi
  have hdiv : (fun x ↦ divOfGrad (Du x)) =ᵐ[μ] 0 := by
    have hloc : LocallyIntegrableOn (fun x ↦ divOfGrad (Du x)) ΩR volume := by
      have hi : IntegrableOn (fun x ↦ ∑ k : Fin 3, Du x (k, k)) ΩR volume :=
        integrable_finsetSum Finset.univ fun k _ ↦
          (memLp_piLp_apply hDu2 (k, k)).integrable (by norm_num)
      simpa only [divOfGrad_def] using hi.locallyIntegrableOn
    refine ae_eq_zero_of_forall_setIntegral_mul_test_eq_zero hopen hloc fun φ hφ ↦ ?_
    have hi_u (k : Fin 3) : Integrable (fun x ↦ u x k * (partialDerivReal k φ x : ℂ)) μ :=
      (memLp_piLp_apply hu2 k).integrable_mul (memLp_ofReal_smooth (hφ.partialDerivReal k))
    have hd := hdist.2.2.2.1 φ hφ
    rw [integral_finsetSum Finset.univ fun k _ ↦ hi_u k] at hd
    have hsum : ∫ x in ΩR, divOfGrad (Du x) * (φ x : ℂ) =
        ∑ k : Fin 3, ∫ x in ΩR, Du x (k, k) * (φ x : ℂ) := by
      have hi_Du (k : Fin 3) : Integrable (fun x ↦ Du x (k, k) * (φ x : ℂ)) μ :=
        (memLp_piLp_apply hDu2 (k, k)).integrable_mul (memLp_ofReal_smooth hφ)
      simp_rw [divOfGrad_def, Finset.sum_mul]
      exact integral_finsetSum Finset.univ fun k _ ↦ hi_Du k
    rw [hsum]
    have hneg : ∑ k : Fin 3, ∫ x in ΩR, Du x (k, k) * (φ x : ℂ) =
        -∑ k : Fin 3, ∫ x in ΩR, u x k * (partialDerivReal k φ x : ℂ) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hibp := (hhess.1 k k).setIntegral_mul_eq hφ
      rw [multiIndexPartialDeriv_unitMultiIndex, multiIndexAbs_unitMultiIndex, pow_one,
        neg_one_mul] at hibp
      rw [hibp, neg_neg]
    rw [hneg, hd, neg_zero]
  have hmom (j : Fin 3) (φ : Euclid3 → ℝ) (hφ : IsSmoothCompactSupportedOn ΩR φ) :
      ∫ x in ΩR, ((Complex.I * (s : ℂ)) * u x j * (φ x : ℂ) +
        ∑ k : Fin 3, Du x (j, k) * (partialDerivReal k φ x : ℂ) -
        pi x * (partialDerivReal j φ x : ℂ)) = 0 := by
    let Φ : Euclid3 → Fin 3 → ℝ := fun x j' ↦ if j' = j then φ x else 0
    have hΦ (j' : Fin 3) : IsSmoothCompactSupportedOn ΩR (fun x ↦ Φ x j') := by
      by_cases hjj : j' = j
      · simpa [Φ, hjj] using hφ
      · simpa [Φ, hjj] using isSmoothCompactSupportedOn_zero ΩR
    have hd := hdist.2.2.2.2 Φ hΦ
    have hzero_r :
        ∫ x in ΩR, ∑ j' : Fin 3, (0 : Euclid3 → Vec3C) x j' * (Φ x j' : ℂ) = 0 := by simp
    rw [hzero_r] at hd
    have hpart_eq (k : Fin 3) :
        ∫ x in ΩR, u x j *
          (multiIndexPartialDeriv (unitMultiIndex k + unitMultiIndex k) φ x : ℂ) =
        -∫ x in ΩR, Du x (j, k) * (partialDerivReal k φ x : ℂ) := by
      have h1 := (hhess.1 j k).setIntegral_mul_eq (hφ.partialDerivReal k)
      rw [multiIndexPartialDeriv_unitMultiIndex, multiIndexAbs_unitMultiIndex, pow_one,
        neg_one_mul] at h1
      have h2 : multiIndexPartialDeriv (unitMultiIndex k + unitMultiIndex k) φ =
          partialDerivReal k (partialDerivReal k φ) := by
        rw [multiIndexPartialDeriv_add (unitMultiIndex k) (unitMultiIndex k) hφ.2.1,
          multiIndexPartialDeriv_unitMultiIndex, multiIndexPartialDeriv_unitMultiIndex]
      rw [h2]
      exact h1
    have hi1 : Integrable (fun x ↦ (Complex.I * (s : ℂ)) * u x j * (φ x : ℂ)) μ :=
      ((memLp_piLp_apply hu2 j).const_mul _).integrable_mul (memLp_ofReal_smooth hφ)
    have hi2_lap (k : Fin 3) : Integrable (fun x ↦ u x j *
        (multiIndexPartialDeriv (unitMultiIndex k + unitMultiIndex k) φ x : ℂ)) μ :=
      (memLp_piLp_apply hu2 j).integrable_mul (memLp_ofReal_smooth (hφ.multiIndexPartialDeriv _))
    have hi2_grad (k : Fin 3) :
        Integrable (fun x ↦ Du x (j, k) * (partialDerivReal k φ x : ℂ)) μ :=
      (memLp_piLp_apply hDu2 (j, k)).integrable_mul (memLp_ofReal_smooth (hφ.partialDerivReal k))
    have hi3 : Integrable (fun x ↦ pi x * (partialDerivReal j φ x : ℂ)) μ :=
      hpi2.integrable_mul (memLp_ofReal_smooth (hφ.partialDerivReal j))
    have hi12_lap : Integrable (fun x ↦ (Complex.I * (s : ℂ)) * u x j * (φ x : ℂ) -
        ∑ k : Fin 3, u x j *
          (multiIndexPartialDeriv (unitMultiIndex k + unitMultiIndex k) φ x : ℂ)) μ :=
      hi1.sub (integrable_finsetSum Finset.univ fun k _ ↦ hi2_lap k)
    have hlhs : ∫ x in ΩR, ((∑ j' : Fin 3, u x j' *
          ((Complex.I * (s : ℂ)) * (Φ x j' : ℂ) -
            (0 : ℂ) * ((crossE1Euclid3 (WithLp.toLp 2 (Φ x)) j' : ℝ) : ℂ) +
            (0 : ℂ) * (∑ k : Fin 3, ((crossE1Euclid3 x k : ℝ) : ℂ) *
              (partialDerivReal k (fun y ↦ Φ y j') x : ℂ)) -
            (∑ k : Fin 3, (multiIndexPartialDeriv
              (unitMultiIndex k + unitMultiIndex k) (fun y ↦ Φ y j') x : ℂ)) +
            (0 : ℂ) * (partialDerivReal 0 (fun y ↦ Φ y j') x : ℂ))) -
          pi x * ∑ k : Fin 3, (partialDerivReal k (fun y ↦ Φ y k) x : ℂ)) =
        (∫ x in ΩR, (Complex.I * (s : ℂ)) * u x j * (φ x : ℂ)) -
        (∑ k : Fin 3, ∫ x in ΩR, u x j *
          (multiIndexPartialDeriv (unitMultiIndex k + unitMultiIndex k) φ x : ℂ)) -
        (∫ x in ΩR, pi x * (partialDerivReal j φ x : ℂ)) := by
      rw [← integral_finsetSum Finset.univ fun k _ ↦ hi2_lap k,
        ← integral_sub hi1 (integrable_finsetSum Finset.univ fun k _ ↦ hi2_lap k),
        ← integral_sub hi12_lap hi3]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      have hpd0 (k : Fin 3) (x : Euclid3) :
          partialDerivReal k (fun _ ↦ (0 : ℝ)) x = 0 := congrFun (partialDerivReal_const k 0) x
      have hmd0 (k : Fin 3) (x : Euclid3) :
          multiIndexPartialDeriv (unitMultiIndex k + unitMultiIndex k)
            (fun _ ↦ (0 : ℝ)) x = 0 := by
        rw [multiIndexPartialDeriv_add _ _ contDiff_const, multiIndexPartialDeriv_unitMultiIndex,
          multiIndexPartialDeriv_unitMultiIndex, partialDerivReal_const]
        exact congrFun (partialDerivReal_const k 0) x
      dsimp only
      have hΦ_eq : (fun y ↦ Φ y j) = φ := by ext y; simp [Φ]
      have hΦ_ne {j' : Fin 3} (hj' : j' ≠ j) : (fun y ↦ Φ y j') = fun _ ↦ (0 : ℝ) := by
        ext y; simp [Φ, hj']
      have h1_sum : (∑ j' : Fin 3, u x j' *
          ((Complex.I * (s : ℂ)) * (Φ x j' : ℂ) -
            (0 : ℂ) * ((crossE1Euclid3 (WithLp.toLp 2 (Φ x)) j' : ℝ) : ℂ) +
            (0 : ℂ) * (∑ k : Fin 3, ((crossE1Euclid3 x k : ℝ) : ℂ) *
              (partialDerivReal k (fun y ↦ Φ y j') x : ℂ)) -
            (∑ k : Fin 3, (multiIndexPartialDeriv
              (unitMultiIndex k + unitMultiIndex k) (fun y ↦ Φ y j') x : ℂ)) +
            (0 : ℂ) * (partialDerivReal 0 (fun y ↦ Φ y j') x : ℂ))) =
          u x j * ((Complex.I * (s : ℂ)) * (φ x : ℂ) -
            ∑ k : Fin 3, (multiIndexPartialDeriv
              (unitMultiIndex k + unitMultiIndex k) φ x : ℂ)) := by
        rw [Finset.sum_eq_single j]
        · rw [hΦ_eq]; simp [Φ]
        · intro j' _ hj'; rw [hΦ_ne hj']; simp [Φ, hj', hmd0]
        · intro h; exact absurd (Finset.mem_univ j) h
      have h2_sum : (∑ k : Fin 3, (partialDerivReal k (fun y ↦ Φ y k) x : ℂ)) =
          (partialDerivReal j φ x : ℂ) := by
        rw [Finset.sum_eq_single j]
        · rw [hΦ_eq]
        · intro k _ hk; rw [hΦ_ne hk, hpd0, Complex.ofReal_zero]
        · intro h; exact absurd (Finset.mem_univ j) h
      rw [h1_sum, h2_sum, mul_sub, Finset.mul_sum]; ring
    simp only [Complex.ofReal_zero] at hd
    rw [hlhs] at hd
    simp_rw [hpart_eq, Finset.sum_neg_distrib, sub_neg_eq_add] at hd
    have hi2_sum := integrable_finsetSum Finset.univ fun k _ ↦ hi2_grad k
    have hi12_grad : Integrable (fun x ↦ (Complex.I * (s : ℂ)) * u x j * (φ x : ℂ) +
        ∑ k : Fin 3, Du x (j, k) * (partialDerivReal k φ x : ℂ)) μ := hi1.add hi2_sum
    rw [← integral_finsetSum Finset.univ fun k _ ↦ hi2_grad k,
      ← integral_add hi1 hi2_sum, ← integral_sub hi12_grad hi3] at hd
    exact hd
  obtain ⟨hu0, hDu0, hpi0⟩ :=
    weak_stokes_zero_forcing_ae_zero hΩ hR hcompl hhess.1 htrace hdiv hzm hu hDu hpi hmom
  have hD2u0 : D2u =ᵐ[μ] 0 := by
    have hcomp (j k l : Fin 3) : (fun x ↦ D2u x (j, k, l)) =ᵐ[μ] 0 := by
      have hloc : LocallyIntegrableOn (fun x ↦ D2u x (j, k, l)) ΩR volume :=
        IntegrableOn.locallyIntegrableOn
          ((memLp_piLp_apply hD2u (j, k, l)).integrable (by rw [ofReal_two]; norm_num))
      refine ae_eq_zero_of_forall_setIntegral_mul_test_eq_zero hopen hloc fun φ hφ ↦ ?_
      have hibp := (hhess.2 j k l).2.setIntegral_mul_eq hφ
      rw [multiIndexPartialDeriv_unitMultiIndex, multiIndexAbs_unitMultiIndex, pow_one,
        neg_one_mul] at hibp
      have h0 : ∫ x in ΩR, Du x (j, k) * (partialDerivReal l φ x : ℂ) = 0 :=
        integral_eq_zero_of_ae (hDu0.mono fun x hx ↦ by simp [hx])
      rw [h0] at hibp; exact neg_eq_zero.mp hibp.symm
    exact (ae_all_iff.mpr fun p : Fin 3 × Fin 3 × Fin 3 ↦ hcomp p.1 p.2.1 p.2.2).mono
      fun x hx ↦ by ext p; exact hx p
  have hDpi0 : Dpi =ᵐ[μ] 0 := by
    have hcomp (k : Fin 3) : (fun x ↦ Dpi x k) =ᵐ[μ] 0 := by
      have hloc : LocallyIntegrableOn (fun x ↦ Dpi x k) ΩR volume :=
        IntegrableOn.locallyIntegrableOn
          ((memLp_piLp_apply hDpi k).integrable (by rw [ofReal_two]; norm_num))
      refine ae_eq_zero_of_forall_setIntegral_mul_test_eq_zero hopen hloc fun φ hφ ↦ ?_
      have hibp := (hpgrad k).setIntegral_mul_eq hφ
      rw [multiIndexPartialDeriv_unitMultiIndex, multiIndexAbs_unitMultiIndex, pow_one,
        neg_one_mul] at hibp
      have h0 : ∫ x in ΩR, pi x * (partialDerivReal k φ x : ℂ) = 0 :=
        integral_eq_zero_of_ae (hpi0.mono fun x hx ↦ by simp [hx])
      rw [h0] at hibp; exact neg_eq_zero.mp hibp.symm
    exact (ae_all_iff.mpr hcomp).mono fun x hx ↦ by ext k; exact hx k
  exact ⟨hu0, hDu0, hD2u0, hpi0, hDpi0⟩

/-- **Uniqueness of strong $L^q$ ($q \ge 2$) Dirichlet Stokes resolvent solutions on $\Omega_R$**:
follows from the $L^2$ uniqueness theorem by finite-measure exponent monotonicity. -/
theorem ae_eq_zero_of_isDirichletStokesResolventOn_of_ge_two {Ω : Set Euclid3} {R q s : ℝ}
    (hΩ : IsExteriorCkHolderDomain 1 1 Ω) (hR : 0 < R) (hcompl : Ωᶜ ⊆ ball 0 R)
    (hq : 2 ≤ q) {u : Euclid3 → Vec3C} {Du : Euclid3 → Mat3C} {D2u : Euclid3 → Hess3C}
    {pi : Euclid3 → ℂ} {Dpi : Euclid3 → Vec3C}
    (hsol : IsDirichletStokesResolventOn (truncatedDomain Ω R) q s 0 u Du D2u pi Dpi)
    (hzm : IsZeroMeanOn (truncatedDomain Ω R) pi)
    (hu : MemLp u (ENNReal.ofReal q) (volume.restrict (truncatedDomain Ω R)))
    (hDu : MemLp Du (ENNReal.ofReal q) (volume.restrict (truncatedDomain Ω R)))
    (hD2u : MemLp D2u (ENNReal.ofReal q) (volume.restrict (truncatedDomain Ω R)))
    (hpi : MemLp pi (ENNReal.ofReal q) (volume.restrict (truncatedDomain Ω R)))
    (hDpi : MemLp Dpi (ENNReal.ofReal q) (volume.restrict (truncatedDomain Ω R))) :
    let μ := volume.restrict (truncatedDomain Ω R)
    u =ᵐ[μ] 0 ∧ Du =ᵐ[μ] 0 ∧ D2u =ᵐ[μ] 0 ∧ pi =ᵐ[μ] 0 ∧ Dpi =ᵐ[μ] 0 := by
  have : IsFiniteMeasure (volume.restrict (truncatedDomain Ω R)) :=
    isFiniteMeasure_truncatedDomain
  have hle : ENNReal.ofReal 2 ≤ ENNReal.ofReal q := ENNReal.ofReal_le_ofReal hq
  have htr2 : HasZeroDirichletTraceOn (truncatedDomain Ω R) 2 u Du :=
    hasZeroDirichletTraceOn_mono_exponent_of_subset_ball (isOpen_truncatedDomain hΩ.isOpen R) hR
      (truncatedDomain_subset_ball Ω R) (by norm_num) hq hsol.2.1
  exact ae_eq_zero_of_isDirichletStokesResolventOn_L2 hΩ hR hcompl
    ⟨hsol.1, htr2, hsol.2.2.1, hsol.2.2.2⟩ hzm
    (hu.mono_exponent hle) (hDu.mono_exponent hle) (hD2u.mono_exponent hle)
    (hpi.mono_exponent hle) (hDpi.mono_exponent hle)

end Uniqueness

end TauCeti.PDE

end
