/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.NonlinearPotentialPDE.RenormalizedPLaplacian.BesselWolff
public import PaperLib.Analysis.NonlinearPotentialPDE.RenormalizedPLaplacian.Solution
public import PaperLib.Analysis.NonlinearPotentialPDE.RenormalizedPLaplacian.Truncation
import PaperLib.Analysis.NonlinearPotentialPDE.RenormalizedMeasures

/-!
# Dal Maso–Murat–Orsina–Prignet Renormalized Stability Proof

This module completes the proof of the Dal Maso–Murat–Orsina–Prignet renormalized stability
theorem by identifying the narrow limits $\lambda_k^\pm \to \mu_s^\pm$ on $\Omega$ via the
positive-tail limit identity, the exact limit renormalized equation, Stone–Weierstrass smooth
approximation on $\overline{\Omega}$, and sign-reversal symmetry, then assembling
`IsSignedRenormalizedPLaplaceSol` for the limit function.

## Main declarations

* `TauCeti.PDE.dalMasoMurat_renormalizedStability_proof`: complete proof of the
  Dal Maso–Murat–Orsina–Prignet renormalized stability and compactness theorem for signed
  renormalized $p$-Laplace solutions.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal InnerProductSpace

namespace TauCeti.PDE

open PaperLib.Analysis.NonlinearPotentialPDE

section StabilitySection

variable {N : ℕ}

private lemma integrable_norm_rpow_of_memLp {r : ℝ} (hr : 0 < r)
    {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {v : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hv : MemLp v (ENNReal.ofReal r) (volume.restrict Ω)) :
    Integrable (fun x ↦ ‖v x‖ ^ r) (volume.restrict Ω) := by
  simpa [ENNReal.toReal_ofReal hr.le] using
    hv.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hr).ne' ENNReal.ofReal_ne_top

private lemma neg_mem_Icc_symm (k : ℝ) (a : EReal) :
    (((-k : ℝ) : EReal) ≤ -a ∧ -a ≤ (k : EReal)) ↔
      (((-k : ℝ) : EReal) ≤ a ∧ a ≤ (k : EReal)) := by
  simp only [EReal.coe_neg]
  constructor <;> rintro ⟨h1, h2⟩ <;>
    exact ⟨by simpa using EReal.neg_le_neg_iff.mpr h2,
      by simpa using EReal.neg_le_neg_iff.mpr h1⟩

private lemma neg_mem_Ioo_symm (k : ℝ) (a : EReal) :
    (((-k : ℝ) : EReal) < -a ∧ -a < (k : EReal)) ↔
      (((-k : ℝ) : EReal) < a ∧ a < (k : EReal)) := by
  simp only [EReal.coe_neg]
  constructor <;> rintro ⟨h1, h2⟩ <;>
    exact ⟨by simpa using EReal.neg_lt_neg_iff.mpr h2,
      by simpa using EReal.neg_lt_neg_iff.mpr h1⟩

private lemma norm_rampPos_mul_inner_le {t Gψ : ℝ} {v w : EuclideanSpace ℝ (Fin N)}
    (hr : 0 ≤ rampPos 1 t ∧ rampPos 1 t ≤ 1) (hw : ‖w‖ ≤ Gψ) :
    ‖rampPos 1 t * ⟪v, w⟫_ℝ‖ ≤ Gψ * ‖v‖ := by
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hr.1]
  refine (mul_le_of_le_one_left (abs_nonneg _) hr.2).trans ?_
  exact (abs_real_inner_le_norm v w).trans (by
    rw [mul_comm]; exact mul_le_mul_of_nonneg_right hw (norm_nonneg v))

private lemma isSignedCapacityDecomp_neg {p : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {μ₀Pos μ₀Neg μsPos μsNeg : Measure (EuclideanSpace ℝ (Fin N))}
    {f : EuclideanSpace ℝ (Fin N) → ℝ}
    {g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hd : IsSignedCapacityDecomp p Ω μ₀Pos μ₀Neg μsPos μsNeg f g) :
    IsSignedCapacityDecomp p Ω μ₀Neg μ₀Pos μsNeg μsPos (-f) (-g) := by
  rcases isSignedCapacityDecomp_iff.mp hd with
    ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
  refine isSignedCapacityDecomp_iff.mpr
    ⟨h2, h1, h4, h3, h6, h5, h8, h7, h9.symm, h10.neg, h11.neg, fun φ hcd hcs hts ↦ ?_⟩
  have hrep := h12 φ hcd hcs hts
  have h1eq : ∫ x in Ω, (-f) x * φ x ∂volume = -(∫ x in Ω, f x * φ x ∂volume) := by
    rw [← integral_neg]; exact integral_congr_ae (Eventually.of_forall fun x ↦ by simp)
  have h2eq : ∫ x in Ω, (fderiv ℝ φ x) ((-g) x) ∂volume =
      -(∫ x in Ω, (fderiv ℝ φ x) (g x) ∂volume) := by
    rw [← integral_neg]; exact integral_congr_ae (Eventually.of_forall fun x ↦ by simp)
  linarith

private noncomputable def strongTruncLimitNeg {p : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {μ₀PosSeq μ₀NegSeq μsPosSeq μsNegSeq : ℕ → Measure (EuclideanSpace ℝ (Fin N))}
    {fSeq : ℕ → EuclideanSpace ℝ (Fin N) → ℝ}
    {gSeq : ℕ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {uSeq : ℕ → EuclideanSpace ℝ (Fin N) → EReal}
    {huSeq : ∀ n, IsSignedRenormalizedPLaplaceSol p Ω (μ₀PosSeq n) (μ₀NegSeq n)
      (μsPosSeq n) (μsNegSeq n) (fSeq n) (gSeq n) (uSeq n)}
    (S : StrongTruncLimit p Ω μ₀PosSeq μ₀NegSeq μsPosSeq μsNegSeq fSeq gSeq uSeq huSeq)
    (hp1 : 1 < p) (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) :
    StrongTruncLimit p Ω μ₀NegSeq μ₀PosSeq μsNegSeq μsPosSeq
      (fun n ↦ -fSeq n) (fun n ↦ -gSeq n) (fun n ↦ -uSeq n)
      (fun n ↦ isSignedRenormalizedPLaplaceSol_neg hp1 hΩ (huSeq n)) where
  φ := S.φ
  strictMono_φ := S.strictMono_φ
  u := -S.u
  gradU := -S.gradU
  gradTrunc k := Ω.indicator (-S.gradTrunc k)
  meas_u := continuous_neg.measurable.comp S.meas_u
  zero_compl_u x hx := by simp [S.zero_compl_u x hx]
  ae_finite_u := S.ae_finite_u.mono fun _ ⟨hb, ht⟩ ↦
    ⟨fun h ↦ ht (by simpa using congrArg Neg.neg h),
      fun h ↦ hb (by simpa using congrArg Neg.neg h)⟩
  ae_tendsto_u := S.ae_tendsto_u.mono fun _ hx ↦ continuous_neg.continuousAt.tendsto.comp hx
  aestronglyMeasurable_gradU := S.aestronglyMeasurable_gradU.neg
  ae_tendsto_gradU := by
    have hall : ∀ᵐ x ∂(volume.restrict Ω), ∀ n,
        renormGradU (isSignedRenormalizedPLaplaceSol_neg hp1 hΩ (huSeq (S.φ n))) x =
          -renormGradU (huSeq (S.φ n)) x :=
      ae_all_iff.mpr fun n ↦ renormGradU_neg_ae hp1 hΩ hΩb (huSeq (S.φ n))
    filter_upwards [hall, S.ae_tendsto_gradU] with x hxn hx
    exact (continuous_neg.continuousAt.tendsto.comp hx).congr fun n ↦ (hxn n).symm
  hasWeakDirichletGrad_trunc k hk := by
    have hfun : (fun x ↦ symmTruncEReal k ((-S.u) x)) = -(fun x ↦ symmTruncEReal k (S.u x)) :=
      funext fun x ↦ symmTruncEReal_neg hk.le (S.u x)
    rw [hfun]
    exact (S.hasWeakDirichletGrad_trunc k hk).neg hp1 hΩ
  gradTrunc_ae k hk := by
    filter_upwards [S.gradTrunc_ae k hk, ae_restrict_mem hΩ.measurableSet] with x hgt hxΩ
    rw [indicator_of_mem hxΩ, Pi.neg_apply, hgt]
    simp only [Pi.neg_apply, neg_mem_Icc_symm]
    split_ifs <;> simp
  gradTrunc_ae_strict k hk := by
    filter_upwards [S.gradTrunc_ae_strict k hk, ae_restrict_mem hΩ.measurableSet] with x hgt hxΩ
    rw [indicator_of_mem hxΩ, Pi.neg_apply, hgt]
    simp only [Pi.neg_apply, neg_mem_Ioo_symm]
    split_ifs <;> simp
  tendsto_trunc_Lp k hk := by
    refine (S.tendsto_trunc_Lp k hk).congr fun n ↦ ?_
    have heq : (fun x ↦ symmTruncEReal k ((-uSeq (S.φ n)) x) - symmTruncEReal k ((-S.u) x)) =
        -(fun x ↦ symmTruncEReal k (uSeq (S.φ n) x) - symmTruncEReal k (S.u x)) := by
      ext x; simp only [Pi.neg_apply, symmTruncEReal_neg hk.le]; ring
    rw [heq, eLpNorm_neg]
  ae_tendsto_gradTrunc k hk := by
    have hall : ∀ᵐ x ∂(volume.restrict Ω), ∀ n,
        renormGradTrunc (isSignedRenormalizedPLaplaceSol_neg hp1 hΩ (huSeq (S.φ n))) k x =
          -renormGradTrunc (huSeq (S.φ n)) k x :=
      ae_all_iff.mpr fun n ↦ renormGradTrunc_neg_ae hp1 hΩ hΩb (huSeq (S.φ n)) hk
    filter_upwards [hall, S.ae_tendsto_gradTrunc k hk, ae_restrict_mem hΩ.measurableSet]
      with x hxn hx hxΩ
    rw [indicator_of_mem hxΩ, Pi.neg_apply]
    exact (continuous_neg.continuousAt.tendsto.comp hx).congr fun n ↦ (hxn n).symm
  tendsto_gradTrunc_Lp k hk := by
    refine (S.tendsto_gradTrunc_Lp k hk).congr fun n ↦ ?_
    have hae : (fun x ↦
          renormGradTrunc (isSignedRenormalizedPLaplaceSol_neg hp1 hΩ (huSeq (S.φ n))) k x -
          Ω.indicator (-S.gradTrunc k) x) =ᵐ[volume.restrict Ω]
        -(fun x ↦ renormGradTrunc (huSeq (S.φ n)) k x - S.gradTrunc k x) := by
      filter_upwards [renormGradTrunc_neg_ae hp1 hΩ hΩb (huSeq (S.φ n)) hk,
        ae_restrict_mem hΩ.measurableSet] with x hgt hxΩ
      rw [hgt, indicator_of_mem hxΩ, Pi.neg_apply, Pi.neg_apply, Pi.neg_apply]
      abel
    rw [eLpNorm_congr_ae hae, eLpNorm_neg]
  tendsto_weak_fluxTrunc k hk {Φ} hΦ := by
    have hlim : ∫ x in Ω, ⟪pLaplaceVec p (Ω.indicator (-S.gradTrunc k) x), Φ x⟫_ℝ ∂volume =
        ∫ x in Ω, ⟪pLaplaceVec p (S.gradTrunc k x), (-Φ) x⟫_ℝ ∂volume :=
      setIntegral_congr_fun hΩ.measurableSet fun x hxΩ ↦ by
        simp only [indicator_of_mem hxΩ, Pi.neg_apply, pLaplaceVec_neg,
          inner_neg_left, inner_neg_right]
    rw [hlim]
    refine (S.tendsto_weak_fluxTrunc k hk hΦ.neg).congr fun n ↦ ?_
    refine integral_congr_ae ?_
    filter_upwards [renormGradTrunc_neg_ae hp1 hΩ hΩb (huSeq (S.φ n)) hk] with x hgt
    rw [hgt, Pi.neg_apply, Pi.neg_apply, pLaplaceVec_neg, inner_neg_left, inner_neg_right]
  ae_finite_u_diffuse ν hνf hνd := (S.ae_finite_u_diffuse ν hνf hνd).mono fun _ ⟨hb, ht⟩ ↦
    ⟨fun h ↦ ht (by simpa using congrArg Neg.neg h),
      fun h ↦ hb (by simpa using congrArg Neg.neg h)⟩
  ae_tendsto_u_diffuse ν hνf hνd := (S.ae_tendsto_u_diffuse ν hνf hνd).mono fun _ hx ↦
    continuous_neg.continuousAt.tendsto.comp hx
  ae_tendsto_trunc_diffuse k hk ν hνf hνd :=
    (S.ae_tendsto_trunc_diffuse k hk ν hνf hνd).mono fun _ hx ↦ by
      simpa only [Function.comp_def, Pi.neg_apply, symmTruncEReal_neg hk.le] using
        continuous_neg.continuousAt.tendsto.comp hx
  memLp_flux hr1 hrN := by
    convert (S.memLp_flux hr1 hrN).neg using 1
    ext x; simp [pLaplaceVec_neg]
  tendsto_flux_Lr hr1 hrN := by
    refine (S.tendsto_flux_Lr hr1 hrN).congr fun n ↦ ?_
    have hae : (fun x ↦
          pLaplaceVec p
            (renormGradU (isSignedRenormalizedPLaplaceSol_neg hp1 hΩ (huSeq (S.φ n))) x) -
          pLaplaceVec p ((-S.gradU) x)) =ᵐ[volume.restrict Ω]
        -(fun x ↦ pLaplaceVec p (renormGradU (huSeq (S.φ n)) x) - pLaplaceVec p (S.gradU x)) := by
      filter_upwards [renormGradU_neg_ae hp1 hΩ hΩb (huSeq (S.φ n))] with x hgU
      simp only [hgU, Pi.neg_apply, pLaplaceVec_neg]
      abel_nf
    rw [eLpNorm_congr_ae hae, eLpNorm_neg]

private lemma tendsto_setIntegral_sublevel {μ : Measure (EuclideanSpace ℝ (Fin N))}
    {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {u : EuclideanSpace ℝ (Fin N) → EReal} (hu_m : Measurable u)
    (hu_fin : ∀ᵐ x ∂(μ.restrict Ω), u x ≠ ⊥ ∧ u x ≠ ⊤)
    {F : EuclideanSpace ℝ (Fin N) → ℝ} (hF : Integrable F (μ.restrict Ω)) :
    Tendsto (fun k : ℝ ↦
        ∫ x in {y | y ∈ Ω ∧ ((-k : ℝ) : EReal) < u y ∧ u y < (k : EReal)}, F x ∂μ)
      atTop (𝓝 (∫ x in Ω, F x ∂μ)) := by
  have heq : ∀ k : ℝ,
      ∫ x in {y | y ∈ Ω ∧ ((-k : ℝ) : EReal) < u y ∧ u y < (k : EReal)}, F x ∂μ =
      ∫ x in Ω, ({y | ((-k : ℝ) : EReal) < u y ∧ u y < (k : EReal)}).indicator F x ∂μ := fun k ↦ by
    have hm : MeasurableSet {y | ((-k : ℝ) : EReal) < u y ∧ u y < (k : EReal)} :=
      (measurableSet_lt measurable_const hu_m).inter (measurableSet_lt hu_m measurable_const)
    rw [setIntegral_indicator hm]
    rfl
  simp_rw [heq]
  refine tendsto_integral_filter_of_dominated_convergence (fun x ↦ ‖F x‖) ?_ ?_ hF.norm ?_
  · exact Eventually.of_forall fun k ↦ hF.aestronglyMeasurable.indicator
      ((measurableSet_lt measurable_const hu_m).inter (measurableSet_lt hu_m measurable_const))
  · refine Eventually.of_forall fun k ↦ Eventually.of_forall fun x ↦ ?_
    by_cases hx : ((-k : ℝ) : EReal) < u x ∧ u x < (k : EReal)
    · rw [indicator_of_mem hx]
    · rw [indicator_of_notMem hx, norm_zero]; exact norm_nonneg _
  · filter_upwards [hu_fin] with x ⟨hbot, htop⟩
    have hcoe : ((u x).toReal : EReal) = u x := EReal.coe_toReal htop hbot
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioi_mem_atTop |(u x).toReal|] with k (hk : |(u x).toReal| < k)
    have hlt : -k < (u x).toReal ∧ (u x).toReal < k := abs_lt.mp hk
    have hmem : x ∈ {y | ((-k : ℝ) : EReal) < u y ∧ u y < (k : EReal)} := by
      change ((-k : ℝ) : EReal) < u x ∧ u x < (k : EReal)
      rw [← hcoe, EReal.coe_lt_coe_iff, EReal.coe_lt_coe_iff]
      exact hlt
    exact (indicator_of_mem hmem F).symm

private lemma tendsto_integral_tail_flux_inner {p : ℝ} (hp1 : 1 < p) (hpN : p ≤ (N : ℝ))
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {μ₀PosSeq μ₀NegSeq μsPosSeq μsNegSeq : ℕ → Measure (EuclideanSpace ℝ (Fin N))}
    {fSeq : ℕ → EuclideanSpace ℝ (Fin N) → ℝ}
    {gSeq : ℕ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {uSeq : ℕ → EuclideanSpace ℝ (Fin N) → EReal}
    {huSeq : ∀ n, IsSignedRenormalizedPLaplaceSol p Ω (μ₀PosSeq n) (μ₀NegSeq n)
      (μsPosSeq n) (μsNegSeq n) (fSeq n) (gSeq n) (uSeq n)}
    (S : StrongTruncLimit p Ω μ₀PosSeq μ₀NegSeq μsPosSeq μsNegSeq fSeq gSeq uSeq huSeq)
    {ψ : EuclideanSpace ℝ (Fin N) → ℝ} (hψ_cd : ContDiff ℝ 1 ψ)
    {Gψ : ℝ} (hψ_g : ∀ x, ‖gradient ψ x‖ ≤ Gψ) :
    Tendsto (fun n ↦ ∫ x in Ω, rampPos 1 (symmTruncEReal 2 (uSeq (S.φ n) x)) *
        ⟪pLaplaceVec p (renormGradU (huSeq (S.φ n)) x), gradient ψ x⟫_ℝ ∂volume) atTop
      (𝓝 (∫ x in Ω, rampPos 1 (symmTruncEReal 2 (S.u x)) *
        ⟪pLaplaceVec p (S.gradU x), gradient ψ x⟫_ℝ ∂volume)) := by
  have : IsFiniteMeasure (volume.restrict Ω) :=
    ⟨by simpa [Measure.restrict_apply_univ] using hΩb.measure_lt_top⟩
  have h1_lt : (1 : ℝ) < (N : ℝ) / ((N : ℝ) - 1) :=
    (one_lt_div (sub_pos.mpr (hp1.trans_le hpN))).mpr (by linarith)
  have hfl_lp : MemLp (fun x ↦ pLaplaceVec p (S.gradU x)) 1 (volume.restrict Ω) := by
    simpa only [ENNReal.ofReal_one] using S.memLp_flux le_rfl h1_lt
  have hfl_int : Integrable (fun x ↦ ‖pLaplaceVec p (S.gradU x)‖) (volume.restrict Ω) :=
    (memLp_one_iff_integrable.mp hfl_lp).norm
  have hfln_lp : ∀ n,
      MemLp (fun x ↦ pLaplaceVec p (renormGradU (huSeq (S.φ n)) x)) 1 (volume.restrict Ω) :=
    fun n ↦ by
      have hmid : 1 < (1 + (N : ℝ) / ((N : ℝ) - 1)) / 2 := by linarith
      have hlt : (1 + (N : ℝ) / ((N : ℝ) - 1)) / 2 < (N : ℝ) / ((N : ℝ) - 1) := by linarith
      have hsub := (memLp_pLaplaceVec_renormGradU (huSeq (S.φ n)) hmid hlt).sub
        (S.memLp_flux hmid.le hlt)
      have h1 : MemLp (fun x ↦ pLaplaceVec p (renormGradU (huSeq (S.φ n)) x) -
          pLaplaceVec p (S.gradU x)) 1 (volume.restrict Ω) :=
        hsub.mono_exponent (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hmid.le)
      exact (h1.add hfl_lp).ae_eq (Eventually.of_forall fun x ↦ by simp)
  have hrp := rampPos_props (M := (1 : ℝ)) zero_lt_one
  have hTr_ae : ∀ᵐ x ∂(volume.restrict Ω),
      Tendsto (fun n ↦ symmTruncEReal 2 (uSeq (S.φ n) x)) atTop (𝓝 (symmTruncEReal 2 (S.u x))) :=
    S.ae_tendsto_u.mono fun _ hx ↦
      (continuous_symmTruncEReal (by norm_num : (0 : ℝ) ≤ 2)).continuousAt.tendsto.comp hx
  have hTr_m : ∀ n, Measurable (fun x ↦ symmTruncEReal 2 (uSeq (S.φ n) x)) := fun n ↦
    (continuous_symmTruncEReal (by norm_num : (0 : ℝ) ≤ 2)).measurable.comp (huSeq (S.φ n)).1
  have hgψ_asm : AEStronglyMeasurable (gradient ψ) (volume.restrict Ω) :=
    (hψ_cd.continuous_gradient one_ne_zero).aestronglyMeasurable
  have hpart2 : Tendsto (fun n ↦ ∫ x in Ω, rampPos 1 (symmTruncEReal 2 (uSeq (S.φ n) x)) *
        ⟪pLaplaceVec p (S.gradU x), gradient ψ x⟫_ℝ ∂volume) atTop
      (𝓝 (∫ x in Ω, rampPos 1 (symmTruncEReal 2 (S.u x)) *
        ⟪pLaplaceVec p (S.gradU x), gradient ψ x⟫_ℝ ∂volume)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun x ↦ Gψ * ‖pLaplaceVec p (S.gradU x)‖)
      (fun n ↦ ((hrp.1.continuous.measurable.comp (hTr_m n)).aestronglyMeasurable).mul
        (hfl_lp.aestronglyMeasurable.inner hgψ_asm))
      (hfl_int.const_mul Gψ)
      (fun n ↦ Eventually.of_forall fun x ↦
        norm_rampPos_mul_inner_le (hrp.2.1 _) (hψ_g x)) ?_
    filter_upwards [hTr_ae] with x hx
    exact (hrp.1.continuous.continuousAt.tendsto.comp hx).mul_const _
  have hdiff_l1 : Tendsto (fun n ↦ (eLpNorm
      (fun x ↦ pLaplaceVec p (renormGradU (huSeq (S.φ n)) x) - pLaplaceVec p (S.gradU x))
      1 (volume.restrict Ω)).toReal) atTop (𝓝 0) := by
    have h1 := S.tendsto_flux_Lr (r := 1) le_rfl h1_lt
    rw [ENNReal.ofReal_one] at h1
    simpa only [Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h1
  have hpart1 : Tendsto (fun n ↦ ∫ x in Ω, rampPos 1 (symmTruncEReal 2 (uSeq (S.φ n) x)) *
        ⟪pLaplaceVec p (renormGradU (huSeq (S.φ n)) x) - pLaplaceVec p (S.gradU x),
          gradient ψ x⟫_ℝ ∂volume) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n ↦ ?_) (by simpa using hdiff_l1.const_mul Gψ)
    have hdn_int : Integrable (fun x ↦ ‖pLaplaceVec p (renormGradU (huSeq (S.φ n)) x) -
        pLaplaceVec p (S.gradU x)‖) (volume.restrict Ω) :=
      (memLp_one_iff_integrable.mp ((hfln_lp n).sub hfl_lp)).norm
    have hni : ‖∫ x in Ω, rampPos 1 (symmTruncEReal 2 (uSeq (S.φ n) x)) *
        ⟪pLaplaceVec p (renormGradU (huSeq (S.φ n)) x) - pLaplaceVec p (S.gradU x),
          gradient ψ x⟫_ℝ ∂volume‖ ≤
        ∫ x in Ω, Gψ * ‖pLaplaceVec p (renormGradU (huSeq (S.φ n)) x) -
          pLaplaceVec p (S.gradU x)‖ ∂volume := by
      refine (norm_integral_le_integral_norm _).trans (setIntegral_mono_on ?_
        (hdn_int.const_mul Gψ) hΩ.measurableSet fun x _ ↦
        norm_rampPos_mul_inner_le (hrp.2.1 _) (hψ_g x))
      exact ((hdn_int.const_mul Gψ).mono'
        (((hrp.1.continuous.measurable.comp (hTr_m n)).aestronglyMeasurable).mul
          (((hfln_lp n).aestronglyMeasurable.sub hfl_lp.aestronglyMeasurable).inner hgψ_asm))
        (Eventually.of_forall fun x ↦ norm_rampPos_mul_inner_le (hrp.2.1 _) (hψ_g x))).norm
    refine hni.trans_eq ?_
    rw [integral_const_mul]
    congr 1
    rw [eLpNorm_one_eq_lintegral_eNorm,
      integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ norm_nonneg _)
        hdn_int.aestronglyMeasurable]
    · congr 1
      exact lintegral_congr fun x ↦ ofReal_norm _
    · exact (hfln_lp n).aestronglyMeasurable.sub hfl_lp.aestronglyMeasurable
  have hsum := hpart1.add hpart2
  rw [zero_add] at hsum
  refine hsum.congr fun n ↦ ?_
  have hi1 : Integrable (fun x ↦ rampPos 1 (symmTruncEReal 2 (uSeq (S.φ n) x)) *
      ⟪pLaplaceVec p (renormGradU (huSeq (S.φ n)) x) - pLaplaceVec p (S.gradU x),
        gradient ψ x⟫_ℝ) (volume.restrict Ω) :=
    ((memLp_one_iff_integrable.mp ((hfln_lp n).sub hfl_lp)).norm.const_mul Gψ).mono'
      (((hrp.1.continuous.measurable.comp (hTr_m n)).aestronglyMeasurable).mul
        (((hfln_lp n).aestronglyMeasurable.sub hfl_lp.aestronglyMeasurable).inner hgψ_asm))
      (Eventually.of_forall fun x ↦ norm_rampPos_mul_inner_le (hrp.2.1 _) (hψ_g x))
  have hi2 : Integrable (fun x ↦ rampPos 1 (symmTruncEReal 2 (uSeq (S.φ n) x)) *
      ⟪pLaplaceVec p (S.gradU x), gradient ψ x⟫_ℝ) (volume.restrict Ω) :=
    (hfl_int.const_mul Gψ).mono'
      (((hrp.1.continuous.measurable.comp (hTr_m n)).aestronglyMeasurable).mul
        (hfl_lp.aestronglyMeasurable.inner hgψ_asm))
      (Eventually.of_forall fun x ↦ norm_rampPos_mul_inner_le (hrp.2.1 _) (hψ_g x))
  rw [← integral_add hi1 hi2]
  refine setIntegral_congr_fun hΩ.measurableSet fun x _ ↦ ?_
  rw [inner_sub_left]; ring

/-- **Step 6.3 — Narrow limit identification**: `lamPos ... D k → μsPos` narrowly on `Ω` as
`k → ∞`. -/
private theorem tendstoNarrowOn_lamPos [NeZero N] {p : ℝ} (hp1 : 1 < p) (hpN : p ≤ (N : ℝ))
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {μ₀PosSeq μ₀NegSeq μsPosSeq μsNegSeq : ℕ → Measure (EuclideanSpace ℝ (Fin N))}
    {fSeq : ℕ → EuclideanSpace ℝ (Fin N) → ℝ}
    {gSeq : ℕ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {uSeq : ℕ → EuclideanSpace ℝ (Fin N) → EReal}
    (huSeq : ∀ n, IsSignedRenormalizedPLaplaceSol p Ω (μ₀PosSeq n) (μ₀NegSeq n)
      (μsPosSeq n) (μsNegSeq n) (fSeq n) (gSeq n) (uSeq n))
    (S : StrongTruncLimit p Ω μ₀PosSeq μ₀NegSeq μsPosSeq μsNegSeq fSeq gSeq uSeq huSeq)
    {μ₀Pos μ₀Neg μsPos μsNeg : Measure (EuclideanSpace ℝ (Fin N))}
    {f : EuclideanSpace ℝ (Fin N) → ℝ}
    {g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hdLim : IsSignedCapacityDecomp p Ω μ₀Pos μ₀Neg μsPos μsNeg f g)
    (hf_weak : ∀ ψ : EuclideanSpace ℝ (Fin N) → ℝ, Measurable ψ → (∃ M : ℝ, ∀ x, |ψ x| ≤ M) →
      Tendsto (fun n ↦ ∫ x in Ω, fSeq n x * ψ x ∂volume) atTop
        (𝓝 (∫ x in Ω, f x * ψ x ∂volume)))
    (hg_conv : Tendsto (fun n ↦ eLpNorm (fun x ↦ gSeq n x - g x)
      (ENNReal.ofReal (p / (p - 1))) (volume.restrict Ω)) atTop (𝓝 0))
    (hμsPos : TendstoNarrowOn Ω atTop μsPosSeq μsPos)
    (D : RenormLimit p Ω μ₀Pos μ₀Neg)
    (hDu : D.u = S.u) (hDgU : D.gradU = S.gradU) :
    TendstoNarrowOn Ω atTop (lamPos hp1 hΩ hΩb D) μsPos := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have h1_lt : (1 : ℝ) < (N : ℝ) / ((N : ℝ) - 1) :=
    (one_lt_div (sub_pos.mpr (hp1.trans_le hpN))).mpr (by linarith)
  have : IsFiniteMeasure (volume.restrict Ω) :=
    ⟨by simpa [Measure.restrict_apply_univ] using hΩb.measure_lt_top⟩
  rcases isSignedCapacityDecomp_iff.mp hdLim with
    ⟨hμ0P_fin, hμ0N_fin, hμsP_fin, _, hμ0P_dif, hμ0N_dif, _, _, _, hf_int, hg_lp, _⟩
  have hrp := rampPos_props (M := (1 : ℝ)) zero_lt_one
  obtain ⟨Dh, hDh_pos, hDh_all⟩ := exists_deriv_rampPos_bound
  have hDh_abs : ∀ t, |deriv (rampPos 1) t| ≤ Dh := fun t ↦ by
    have h := hDh_all zero_lt_one t
    rw [abs_of_nonneg h.1]; simpa using h.2.1
  have hrp_zero0 : ∀ t : ℝ, t ≤ 0 → rampPos 1 t = 0 := fun t ht ↦ hrp.2.2.1 t (by linarith)
  have hrp_one2 : ∀ t : ℝ, 2 ≤ t → rampPos 1 t = 1 := fun t ht ↦ hrp.2.2.2.1 t (by linarith)
  have hrp_b : ∀ t : ℝ, |rampPos 1 t| ≤ 1 := fun t ↦ by
    rw [abs_of_nonneg (hrp.2.1 t).1]; exact (hrp.2.1 t).2
  have hfl_lp : MemLp (fun x ↦ pLaplaceVec p (S.gradU x)) 1 (volume.restrict Ω) := by
    simpa only [ENNReal.ofReal_one] using S.memLp_flux le_rfl h1_lt
  have hfl_int : Integrable (fun x ↦ ‖pLaplaceVec p (S.gradU x)‖) (volume.restrict Ω) :=
    (memLp_one_iff_integrable.mp hfl_lp).norm
  have hgt2_int : Integrable (fun x ↦ ‖S.gradTrunc 2 x‖ ^ p) (volume.restrict Ω) :=
    integrable_norm_rpow_of_memLp hp0
      (hasWeakDirichletGrad_iff.mp (S.hasWeakDirichletGrad_trunc 2 zero_lt_two)).2.2.1
  have hTr2_m : Measurable (fun x ↦ symmTruncEReal 2 (S.u x)) :=
    (continuous_symmTruncEReal (by norm_num : (0 : ℝ) ≤ 2)).measurable.comp S.meas_u
  have hC1_tend : ∀ {ψ : EuclideanSpace ℝ (Fin N) → ℝ} (hψ_cd : ContDiff ℝ 1 ψ)
      {Bψ Gψ : ℝ} (hBψ : 0 ≤ Bψ) (hGψ : 0 ≤ Gψ)
      (hψ_b : ∀ x, |ψ x| ≤ Bψ) (hψ_g : ∀ x, ‖gradient ψ x‖ ≤ Gψ),
      Tendsto (fun k : ℝ ↦ ∫ x in Ω, ψ x ∂(lamPos hp1 hΩ hΩb D k)) atTop
        (𝓝 (∫ x in Ω, ψ x ∂μsPos)) := by
    intro ψ hψ_cd Bψ Gψ hBψ hGψ hψ_b hψ_g
    let φ : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ rampPos 1 (symmTruncEReal 2 (S.u x)) * ψ x
    let gφ0 : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) :=
      Ω.indicator fun x ↦ deriv (rampPos 1) (symmTruncEReal 2 (S.u x)) • S.gradTrunc 2 x
    let gφ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) :=
      Ω.indicator fun x ↦ ψ x • gφ0 x + rampPos 1 (symmTruncEReal 2 (S.u x)) • gradient ψ x
    have hw0 : HasWeakDirichletGrad p Ω (fun x ↦ rampPos 1 (symmTruncEReal 2 (S.u x))) gφ0 :=
      (S.hasWeakDirichletGrad_trunc 2 zero_lt_two).comp_contDiff_zero hp1 hΩ hrp.1
        (hrp_zero0 0 le_rfl) hDh_pos.le hDh_abs
    have hφ_hw : HasWeakDirichletGrad p Ω φ gφ :=
      hw0.mul_contDiff_bounded hp1 hΩ hψ_cd hBψ hGψ hψ_b hψ_g
    have hφ_b : ∀ x, |φ x| ≤ Bψ := fun x ↦ by
      dsimp only [φ]
      rw [abs_mul, abs_of_nonneg (hrp.2.1 _).1]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hrp.2.1 _).2).trans (hψ_b x)
    have hT_en := tendsto_integral_deriv_comp_norm_rpow hp1 hΩ S zero_lt_two hrp.1 hDh_pos.le
      hDh_abs hψ_cd.continuous.aestronglyMeasurable hψ_b
    have hT_fl := tendsto_integral_tail_flux_inner hp1 hpN hΩ hΩb S hψ_cd hψ_g
    have hT_ms : Tendsto (fun n ↦ ∫ x in Ω, ψ x ∂(μsPosSeq (S.φ n))) atTop
        (𝓝 (∫ x in Ω, ψ x ∂μsPos)) :=
      (tendstoNarrowOn_iff.mp hμsPos ψ hψ_cd.continuous ⟨Bψ, hψ_b⟩).comp
        S.strictMono_φ.tendsto_atTop
    have hT_f : Tendsto (fun n ↦ ∫ x in Ω, fSeq (S.φ n) x *
          (rampPos 1 (symmTruncEReal 2 (uSeq (S.φ n) x)) * ψ x) ∂volume) atTop
        (𝓝 (∫ x in Ω, f x * φ x ∂volume)) :=
      tendsto_integral_mul_of_weakL1_ae
        (fun n ↦ (isSignedCapacityDecomp_iff.mp (huSeq (S.φ n)).2.1).2.2.2.2.2.2.2.2.2.1)
        hf_int (fun η hηm hηb ↦ (hf_weak η hηm hηb).comp S.strictMono_φ.tendsto_atTop)
        (fun n ↦ ((hrp.1.continuous.measurable.comp ((continuous_symmTruncEReal
          (by norm_num : (0 : ℝ) ≤ 2)).measurable.comp
          (huSeq (S.φ n)).1)).aestronglyMeasurable).mul hψ_cd.continuous.aestronglyMeasurable)
        ((hrp.1.continuous.measurable.comp hTr2_m).aestronglyMeasurable.mul
          hψ_cd.continuous.aestronglyMeasurable)
        hBψ (fun n ↦ Eventually.of_forall fun x ↦ by
          rw [abs_mul, abs_of_nonneg (hrp.2.1 _).1]
          exact (mul_le_of_le_one_left (abs_nonneg _) (hrp.2.1 _).2).trans (hψ_b x))
        (Eventually.of_forall hφ_b)
        (S.ae_tendsto_u.mono fun x hx ↦
          ((hrp.1.continuous.comp (continuous_symmTruncEReal
            (by norm_num : (0 : ℝ) ≤ 2))).continuousAt.tendsto.comp hx).mul_const (ψ x))
    have hgψ_lp : MemLp (gradient ψ) (ENNReal.ofReal p) (volume.restrict Ω) :=
      MemLp.of_bound (hψ_cd.continuous_gradient one_ne_zero).aestronglyMeasurable Gψ
        (Eventually.of_forall hψ_g)
    have hT_g := tendsto_integral_comp_grad_inner_g hp1 hΩ S hg_lp hg_conv zero_lt_two hrp.1
      zero_le_one hDh_pos.le hrp_b hDh_abs hψ_cd.continuous.aestronglyMeasurable hgψ_lp hBψ hψ_b
    have htail_fg : (∫ x in Ω, deriv (rampPos 1) (symmTruncEReal 2 (S.u x)) * ψ x *
          ‖S.gradTrunc 2 x‖ ^ p ∂volume) +
        (∫ x in Ω, rampPos 1 (symmTruncEReal 2 (S.u x)) *
          ⟪pLaplaceVec p (S.gradU x), gradient ψ x⟫_ℝ ∂volume) -
        (∫ x in Ω, ψ x ∂μsPos) =
        (∫ x in Ω, f x * φ x ∂volume) +
        (∫ x in Ω, ⟪(deriv (rampPos 1) (symmTruncEReal 2 (S.u x)) * ψ x) • S.gradTrunc 2 x +
          rampPos 1 (symmTruncEReal 2 (S.u x)) • gradient ψ x, g x⟫_ℝ ∂volume) := by
      refine tendsto_nhds_unique ((hT_en.add hT_fl).sub hT_ms) ((hT_f.add hT_g).congr fun n ↦ ?_)
      exact (renorm_tail_pos_eq hp1 hpN hΩ hΩb (huSeq (S.φ n)) zero_lt_two hrp.1 hrp_zero0
        hrp_one2 hψ_cd hBψ hGψ hψ_b hψ_g).symm
    have hpair := signedCapacityDecomp_pairing_of_hasWeakDirichletGrad hp1 hdLim hφ_hw hBψ hφ_b
    have hgφ_eq_g : ∫ x in Ω, ⟪gφ x, g x⟫_ℝ ∂volume =
        ∫ x in Ω, ⟪(deriv (rampPos 1) (symmTruncEReal 2 (S.u x)) * ψ x) • S.gradTrunc 2 x +
          rampPos 1 (symmTruncEReal 2 (S.u x)) • gradient ψ x, g x⟫_ℝ ∂volume :=
      setIntegral_congr_fun hΩ.measurableSet fun x hxΩ ↦ by
        simp only [gφ, gφ0, indicator_of_mem hxΩ, smul_smul, mul_comm (ψ x)]
    rw [hgφ_eq_g] at hpair
    have hStepA : (∫ x in Ω, deriv (rampPos 1) (symmTruncEReal 2 (S.u x)) * ψ x *
          ‖S.gradTrunc 2 x‖ ^ p ∂volume) +
        (∫ x in Ω, rampPos 1 (symmTruncEReal 2 (S.u x)) *
          ⟪pLaplaceVec p (S.gradU x), gradient ψ x⟫_ℝ ∂volume) -
        (∫ x in Ω, ψ x ∂μsPos) =
        (∫ x in Ω, φ x ∂μ₀Pos) - (∫ x in Ω, φ x ∂μ₀Neg) := by linarith
    let FJ : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦
      rampPos 1 (symmTruncEReal 2 (S.u x)) * ⟪pLaplaceVec p (S.gradU x), gradient ψ x⟫_ℝ
    have hFJ_int : Integrable FJ (volume.restrict Ω) :=
      (hfl_int.const_mul Gψ).mono'
        ((hrp.1.continuous.measurable.comp hTr2_m).aestronglyMeasurable.mul
          (hfl_lp.aestronglyMeasurable.inner (hψ_cd.continuous_gradient
            one_ne_zero).aestronglyMeasurable))
        (Eventually.of_forall fun x ↦ norm_rampPos_mul_inner_le (hrp.2.1 _) (hψ_g x))
    have hStepB : ∀ k : ℝ, 2 < k →
        ∫ x in Ω, ψ x ∂(lamPos hp1 hΩ hΩb D k) =
        (∫ x in Ω, ψ x ∂μsPos) +
          ((∫ x in {y | y ∈ Ω ∧ ((-k : ℝ) : EReal) < S.u y ∧ S.u y < (k : EReal)}, FJ x ∂volume) -
            (∫ x in Ω, FJ x ∂volume)) +
          ((∫ x in Ω, φ x ∂μ₀Pos) -
            (∫ x in {y | y ∈ Ω ∧ ((-k : ℝ) : EReal) < S.u y ∧ S.u y < (k : EReal)}, φ x ∂μ₀Pos)) -
          ((∫ x in Ω, φ x ∂μ₀Neg) -
            (∫ x in {y | y ∈ Ω ∧ ((-k : ℝ) : EReal) < S.u y ∧ S.u y < (k : EReal)}, φ x ∂μ₀Neg)) :=
      fun k hk2 ↦ by
        have hk : 0 < k := by linarith
        have hreq := renormLimit_eq hp1 hΩ hΩb D hk hφ_hw hBψ hφ_b
        rw [hDu, hDgU] at hreq
        set S_k : Set (EuclideanSpace ℝ (Fin N)) :=
          {y | y ∈ Ω ∧ ((-k : ℝ) : EReal) < S.u y ∧ S.u y < (k : EReal)}
        have hSk_m : MeasurableSet S_k :=
          hΩ.measurableSet.inter ((measurableSet_lt measurable_const S.meas_u).inter
            (measurableSet_lt S.meas_u measurable_const))
        have hSk_sub : S_k ⊆ Ω := fun _ h ↦ h.1
        have hlamP_eq : ∫ x in Ω, φ x ∂(lamPos hp1 hΩ hΩb D k) =
            ∫ x in Ω, ψ x ∂(lamPos hp1 hΩ hΩb D k) := by
          have hae : ∀ᵐ x ∂((lamPos hp1 hΩ hΩb D k).restrict Ω),
              x ∈ Ω ∧ S.u x = (k : EReal) := by
            have h0 := lamPos_compl_eq_zero hp1 hΩ hΩb D hk
            rw [hDu] at h0
            exact ae_restrict_of_ae (ae_iff.mpr h0)
          refine integral_congr_ae (hae.mono fun x ⟨_, hux⟩ ↦ ?_)
          dsimp only [φ]
          have htr2 : symmTruncEReal 2 (S.u x) = 2 := by
            rw [hux, symmTruncEReal_coe, symmTrunc_def, min_eq_left hk2.le,
              max_eq_right (by norm_num)]
          rw [htr2, hrp_one2 2 le_rfl, one_mul]
        have hlamN_zero : ∫ x in Ω, φ x ∂(lamNeg hp1 hΩ hΩb D k) = 0 := by
          have hae : ∀ᵐ x ∂((lamNeg hp1 hΩ hΩb D k).restrict Ω),
              x ∈ Ω ∧ S.u x = ((-k : ℝ) : EReal) := by
            have h0 := lamNeg_compl_eq_zero hp1 hΩ hΩb D hk
            rw [hDu] at h0
            exact ae_restrict_of_ae (ae_iff.mpr h0)
          refine integral_eq_zero_of_ae (hae.mono fun x ⟨_, hux⟩ ↦ ?_)
          dsimp only [φ]
          have htr2 : symmTruncEReal 2 (S.u x) = -2 := by
            rw [hux, symmTruncEReal_coe, symmTrunc_def, min_eq_right (by linarith),
              max_eq_left (by linarith)]
          rw [htr2, hrp_zero0 (-2) (by norm_num), zero_mul]
          rfl
        have hgrad_split : ∫ x in S_k, ⟪pLaplaceVec p (S.gradU x), gφ x⟫_ℝ ∂volume =
            (∫ x in Ω, deriv (rampPos 1) (symmTruncEReal 2 (S.u x)) * ψ x *
              ‖S.gradTrunc 2 x‖ ^ p ∂volume) +
            (∫ x in S_k, FJ x ∂volume) := by
          have hT1_int : Integrable (fun x ↦ deriv (rampPos 1) (symmTruncEReal 2 (S.u x)) * ψ x *
              ‖S.gradTrunc 2 x‖ ^ p) (volume.restrict Ω) :=
            (hgt2_int.const_mul (Dh * Bψ)).mono'
              ((((hrp.1.continuous_deriv le_rfl).measurable.comp hTr2_m).aestronglyMeasurable.mul
                hψ_cd.continuous.aestronglyMeasurable).mul hgt2_int.aestronglyMeasurable)
              (Eventually.of_forall fun x ↦ by
                rw [Real.norm_eq_abs, abs_mul, abs_mul,
                  abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p)]
                exact mul_le_mul_of_nonneg_right
                  (mul_le_mul (hDh_abs _) (hψ_b x) (abs_nonneg _) hDh_pos.le)
                  (Real.rpow_nonneg (norm_nonneg _) p))
          have hT1_sk : ∫ x in S_k, deriv (rampPos 1) (symmTruncEReal 2 (S.u x)) * ψ x *
                ‖S.gradTrunc 2 x‖ ^ p ∂volume =
              ∫ x in Ω, deriv (rampPos 1) (symmTruncEReal 2 (S.u x)) * ψ x *
                ‖S.gradTrunc 2 x‖ ^ p ∂volume := by
            rw [← inter_eq_right.mpr hSk_sub, ← setIntegral_indicator hSk_m]
            refine setIntegral_congr_ae hΩ.measurableSet ?_
            filter_upwards [(ae_restrict_iff' hΩ.measurableSet).mp
              (S.gradTrunc_ae_strict 2 zero_lt_two)] with x hgt hxΩ
            have hgt' := hgt hxΩ
            by_cases hx2 : ((-2 : ℝ) : EReal) < S.u x ∧ S.u x < (2 : EReal)
            · have hxSk : x ∈ S_k := ⟨hxΩ,
                (EReal.coe_lt_coe_iff.mpr (by linarith : -k < -2)).trans hx2.1,
                hx2.2.trans (EReal.coe_lt_coe_iff.mpr hk2)⟩
              rw [indicator_of_mem hxSk]
            · by_cases hxSk : x ∈ S_k
              · rw [indicator_of_mem hxSk]
              · rw [indicator_of_notMem hxSk, hgt']
                split_ifs with h2
                · exact absurd h2 hx2
                · simp [Real.zero_rpow hp0.ne']
          rw [← hT1_sk, ← integral_add (IntegrableOn.mono_set hT1_int hSk_sub)
            (IntegrableOn.mono_set hFJ_int hSk_sub)]
          refine setIntegral_congr_ae hSk_m ?_
          filter_upwards [(ae_restrict_iff' hΩ.measurableSet).mp
            (S.gradTrunc_ae_strict 2 zero_lt_two)] with x hgt hxSk
          have hxΩ : x ∈ Ω := hxSk.1
          have hgt' := hgt hxΩ
          simp only [gφ, gφ0, indicator_of_mem hxΩ, inner_add_right, inner_smul_right, FJ]
          have hinner_eq : ⟪pLaplaceVec p (S.gradU x), S.gradTrunc 2 x⟫_ℝ =
              ‖S.gradTrunc 2 x‖ ^ p := by
            rw [hgt']
            split_ifs
            · exact inner_pLaplaceVec_self hp1 (S.gradU x)
            · simp [Real.zero_rpow hp0.ne']
          rw [hinner_eq]; ring
        rw [hlamP_eq, hlamN_zero, hgrad_split] at hreq
        linarith
    have hlimJ := tendsto_setIntegral_sublevel S.meas_u S.ae_finite_u hFJ_int
    have hφ_intP : Integrable φ (μ₀Pos.restrict Ω) :=
      (integrable_const Bψ).mono'
        ((hrp.1.continuous.measurable.comp hTr2_m).aestronglyMeasurable.mul
          hψ_cd.continuous.aestronglyMeasurable)
        (Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hφ_b x)
    have hφ_intN : Integrable φ (μ₀Neg.restrict Ω) :=
      (integrable_const Bψ).mono'
        ((hrp.1.continuous.measurable.comp hTr2_m).aestronglyMeasurable.mul
          hψ_cd.continuous.aestronglyMeasurable)
        (Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hφ_b x)
    have hlimP := tendsto_setIntegral_sublevel S.meas_u
      (S.ae_finite_u_diffuse μ₀Pos hμ0P_fin hμ0P_dif) hφ_intP
    have hlimN := tendsto_setIntegral_sublevel S.meas_u
      (S.ae_finite_u_diffuse μ₀Neg hμ0N_fin hμ0N_dif) hφ_intN
    have hcomb : Tendsto (fun k : ℝ ↦ (∫ x in Ω, ψ x ∂μsPos) +
        ((∫ x in {y | y ∈ Ω ∧ ((-k : ℝ) : EReal) < S.u y ∧ S.u y < (k : EReal)}, FJ x ∂volume) -
          (∫ x in Ω, FJ x ∂volume)) +
        ((∫ x in Ω, φ x ∂μ₀Pos) -
          (∫ x in {y | y ∈ Ω ∧ ((-k : ℝ) : EReal) < S.u y ∧ S.u y < (k : EReal)}, φ x ∂μ₀Pos)) -
        ((∫ x in Ω, φ x ∂μ₀Neg) -
          (∫ x in {y | y ∈ Ω ∧ ((-k : ℝ) : EReal) < S.u y ∧ S.u y < (k : EReal)}, φ x ∂μ₀Neg)))
        atTop (𝓝 (∫ x in Ω, ψ x ∂μsPos)) := by
      have h1 : Tendsto (fun k : ℝ ↦
          (∫ x in {y | y ∈ Ω ∧ ((-k : ℝ) : EReal) < S.u y ∧ S.u y < (k : EReal)}, FJ x ∂volume) -
            (∫ x in Ω, FJ x ∂volume)) atTop (𝓝 0) := by
        simpa [sub_self] using hlimJ.sub_const (∫ x in Ω, FJ x ∂volume)
      have h2 : Tendsto (fun k : ℝ ↦
          (∫ x in Ω, φ x ∂μ₀Pos) -
            (∫ x in {y | y ∈ Ω ∧ ((-k : ℝ) : EReal) < S.u y ∧ S.u y < (k : EReal)}, φ x ∂μ₀Pos))
          atTop (𝓝 0) := by
        simpa [sub_self] using (tendsto_const_nhds (x := ∫ x in Ω, φ x ∂μ₀Pos)).sub hlimP
      have h3 : Tendsto (fun k : ℝ ↦
          (∫ x in Ω, φ x ∂μ₀Neg) -
            (∫ x in {y | y ∈ Ω ∧ ((-k : ℝ) : EReal) < S.u y ∧ S.u y < (k : EReal)}, φ x ∂μ₀Neg))
          atTop (𝓝 0) := by
        simpa [sub_self] using (tendsto_const_nhds (x := ∫ x in Ω, φ x ∂μ₀Neg)).sub hlimN
      simpa using ((tendsto_const_nhds.add h1).add h2).sub h3
    exact hcomb.congr' (eventually_atTop.mpr ⟨3, fun k hk ↦ (hStepB k (by linarith)).symm⟩)
  have hmass_tend : Tendsto (fun k : ℝ ↦ (lamPos hp1 hΩ hΩb D k Ω).toReal) atTop
      (𝓝 (μsPos Ω).toReal) := by
    have h1 := hC1_tend (ψ := fun _ ↦ (1 : ℝ)) contDiff_const zero_le_one le_rfl
      (fun _ ↦ by norm_num) (fun x ↦ by
        have hg0 : gradient (fun _ : EuclideanSpace ℝ (Fin N) ↦ (1 : ℝ)) x = 0 := by simp [gradient]
        simp only [hg0, norm_zero, le_rfl])
    simpa only [setIntegral_const, smul_eq_mul, mul_one, Measure.real] using h1
  set M : ℝ := (μsPos Ω).toReal + 1
  have hM_pos : 0 < M := by positivity
  have hev_mass : ∀ᶠ k : ℝ in atTop, (lamPos hp1 hΩ hΩb D k Ω).toReal ≤ M :=
    (hmass_tend.eventually (Iio_mem_nhds (by linarith : (μsPos Ω).toReal < M))).mono
      fun _ h ↦ h.le
  refine tendstoNarrowOn_iff.mpr fun ψ hψ_cont ⟨Bψ0, hψ_b0⟩ ↦ ?_
  set Bψ := max Bψ0 0
  have hBψ : 0 ≤ Bψ := le_max_right _ _
  have hψ_b : ∀ x, |ψ x| ≤ Bψ := fun x ↦ (hψ_b0 x).trans (le_max_left _ _)
  refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
  have hη : 0 < ε / (3 * M) := by positivity
  obtain ⟨g0, hg0_cd, hg0_cs, hg0_near⟩ :=
    exists_contDiff_compactSupport_approx_on_isCompact hΩb.isCompact_closure hψ_cont hη
  obtain ⟨Bg, Gg, hBg, hGg, hg0_b, hg0_g⟩ :=
    exists_val_and_grad_bound_of_hasCompactSupport hg0_cd hg0_cs
  have hg0_tend := hC1_tend hg0_cd hBg hGg hg0_b hg0_g
  have hev_g : ∀ᶠ k : ℝ in atTop,
      |(∫ x in Ω, g0 x ∂(lamPos hp1 hΩ hΩb D k)) - (∫ x in Ω, g0 x ∂μsPos)| < ε / 3 :=
    (hg0_tend.eventually (Metric.ball_mem_nhds _ (by positivity : (0 : ℝ) < ε / 3))).mono
      fun k hk ↦ by simpa only [Metric.mem_ball, Real.dist_eq] using hk
  obtain ⟨K0, hK0⟩ := eventually_atTop.mp ((eventually_gt_atTop (0 : ℝ)).and (hev_mass.and hev_g))
  have hbound_meas : ∀ (ν : Measure (EuclideanSpace ℝ (Fin N))),
      IsFiniteMeasure (ν.restrict Ω) →
      |(∫ x in Ω, ψ x ∂ν) - (∫ x in Ω, g0 x ∂ν)| ≤ (ε / (3 * M)) * (ν Ω).toReal := fun ν hν ↦ by
    have hψ_i : Integrable ψ (ν.restrict Ω) :=
      (integrable_const Bψ).mono' hψ_cont.aestronglyMeasurable
        (Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hψ_b x)
    have hg_i : Integrable g0 (ν.restrict Ω) :=
      (integrable_const Bg).mono' hg0_cd.continuous.aestronglyMeasurable
        (Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hg0_b x)
    have hsub_i : Integrable (fun x ↦ ψ x - g0 x) (ν.restrict Ω) := hψ_i.sub hg_i
    rw [← integral_sub hψ_i hg_i, ← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hle := setIntegral_mono_on hsub_i.norm
      (integrable_const (ε / (3 * M))) hΩ.measurableSet fun x hxΩ ↦ by
        rw [Real.norm_eq_abs, abs_sub_comm]; exact (hg0_near x (subset_closure hxΩ)).le
    simpa only [setIntegral_const, smul_eq_mul, Measure.real, mul_comm] using hle
  refine ⟨K0, fun k hk ↦ ?_⟩
  rcases hK0 k hk with ⟨hk0, hkm, hkg⟩
  have h1 := (hbound_meas (lamPos hp1 hΩ hΩb D k) (isFiniteMeasure_lamPos hp1 hΩ hΩb D hk0)).trans
    (mul_le_mul_of_nonneg_left hkm hη.le)
  have h2 := (hbound_meas μsPos hμsP_fin).trans
    (mul_le_mul_of_nonneg_left (by linarith : (μsPos Ω).toReal ≤ M) hη.le)
  have hηM : (ε / (3 * M)) * M = ε / 3 := by field_simp [hM_pos.ne']
  rw [hηM] at h1 h2
  rw [Real.dist_eq]
  have htri : |(∫ x in Ω, ψ x ∂(lamPos hp1 hΩ hΩb D k)) - (∫ x in Ω, ψ x ∂μsPos)| ≤
      |(∫ x in Ω, ψ x ∂(lamPos hp1 hΩ hΩb D k)) - (∫ x in Ω, g0 x ∂(lamPos hp1 hΩ hΩb D k))| +
      |(∫ x in Ω, g0 x ∂(lamPos hp1 hΩ hΩb D k)) - (∫ x in Ω, g0 x ∂μsPos)| +
      |(∫ x in Ω, g0 x ∂μsPos) - (∫ x in Ω, ψ x ∂μsPos)| := by
    calc |(∫ x in Ω, ψ x ∂(lamPos hp1 hΩ hΩb D k)) - (∫ x in Ω, ψ x ∂μsPos)|
        = |((∫ x in Ω, ψ x ∂(lamPos hp1 hΩ hΩb D k)) - (∫ x in Ω, g0 x ∂(lamPos hp1 hΩ hΩb D k))) +
            (((∫ x in Ω, g0 x ∂(lamPos hp1 hΩ hΩb D k)) - (∫ x in Ω, g0 x ∂μsPos)) +
            ((∫ x in Ω, g0 x ∂μsPos) - (∫ x in Ω, ψ x ∂μsPos)))| := by ring_nf
      _ ≤ _ := (abs_add_le _ _).trans (by
          linarith [abs_add_le
            ((∫ x in Ω, g0 x ∂(lamPos hp1 hΩ hΩb D k)) - (∫ x in Ω, g0 x ∂μsPos))
            ((∫ x in Ω, g0 x ∂μsPos) - (∫ x in Ω, ψ x ∂μsPos))])
  rw [abs_sub_comm (∫ x in Ω, g0 x ∂μsPos)] at htri
  linarith

/-- Complete proof of the Dal Maso–Murat–Orsina–Prignet renormalized stability theorem, yielding a
subsequence converging a.e. on $\Omega$ to a signed renormalized $p$-Laplace solution with strong
$W_0^{1,p}(\Omega)$ convergence of the truncations $T_k(u_{\varphi(n)}) \to T_k(u)$ (both values and
weak Dirichlet gradients in $L^p(\Omega)$) and $\nu$-a.e. truncation convergence for every finite
$p$-capacity diffuse measure $\nu$. -/
public theorem dalMasoMurat_renormalizedStability_proof [NeZero N] {p : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {μ₀PosSeq μ₀NegSeq μsPosSeq μsNegSeq : ℕ → Measure (EuclideanSpace ℝ (Fin N))}
    {fSeq : ℕ → EuclideanSpace ℝ (Fin N) → ℝ}
    {gSeq : ℕ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {uSeq : ℕ → EuclideanSpace ℝ (Fin N) → EReal}
    {μ₀Pos μ₀Neg μsPos μsNeg : Measure (EuclideanSpace ℝ (Fin N))}
    {f : EuclideanSpace ℝ (Fin N) → ℝ}
    {g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hp1 : 1 < p) (hpN : p ≤ (N : ℝ)) (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hdSeq : ∀ n, IsSignedCapacityDecomp p Ω
      (μ₀PosSeq n) (μ₀NegSeq n) (μsPosSeq n) (μsNegSeq n) (fSeq n) (gSeq n))
    (hdLim : IsSignedCapacityDecomp p Ω μ₀Pos μ₀Neg μsPos μsNeg f g)
    (huSeq : ∀ n, IsSignedRenormalizedPLaplaceSol p Ω
      (μ₀PosSeq n) (μ₀NegSeq n) (μsPosSeq n) (μsNegSeq n) (fSeq n) (gSeq n) (uSeq n))
    (hf_weak : ∀ ψ : EuclideanSpace ℝ (Fin N) → ℝ, Measurable ψ → (∃ M : ℝ, ∀ x, |ψ x| ≤ M) →
      Tendsto (fun n ↦ ∫ x in Ω, fSeq n x * ψ x ∂volume) atTop
        (𝓝 (∫ x in Ω, f x * ψ x ∂volume)))
    (hg_conv : Tendsto (fun n ↦ eLpNorm (fun x ↦ gSeq n x - g x)
      (ENNReal.ofReal (p / (p - 1))) (volume.restrict Ω)) atTop (𝓝 0))
    (hg_bdd : ∃ C : ℝ, ∀ n, ∀ φ : EuclideanSpace ℝ (Fin N) → ℝ,
      ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Ω → (∀ x, |φ x| ≤ 1) →
      |∫ x in Ω, (fderiv ℝ φ x) (gSeq n x) ∂volume| ≤ C)
    (hμsPos : TendstoNarrowOn Ω atTop μsPosSeq μsPos)
    (hμsNeg : TendstoNarrowOn Ω atTop μsNegSeq μsNeg) :
    ∃ (φ : ℕ → ℕ) (u : EuclideanSpace ℝ (Fin N) → EReal),
      StrictMono φ ∧ IsSignedRenormalizedPLaplaceSol p Ω μ₀Pos μ₀Neg μsPos μsNeg f g u ∧
      (∀ᵐ x ∂(volume.restrict Ω), Tendsto (fun n ↦ uSeq (φ n) x) atTop (𝓝 (u x))) ∧
      ∀ k : ℝ, 0 < k →
        Tendsto (fun n ↦ eLpNorm (fun x ↦ symmTruncEReal k (uSeq (φ n) x) -
          symmTruncEReal k (u x)) (ENNReal.ofReal p) (volume.restrict Ω)) atTop (𝓝 0) ∧
        (∃ (gradTruncSeq : ℕ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
           (gradTruncLim : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)),
          (∀ n, HasWeakDirichletGrad p Ω (fun x ↦ symmTruncEReal k (uSeq (φ n) x))
            (gradTruncSeq n)) ∧
          HasWeakDirichletGrad p Ω (fun x ↦ symmTruncEReal k (u x)) gradTruncLim ∧
          Tendsto (fun n ↦ eLpNorm (fun x ↦ gradTruncSeq n x - gradTruncLim x)
            (ENNReal.ofReal p) (volume.restrict Ω)) atTop (𝓝 0)) ∧
        ∀ ν : Measure (EuclideanSpace ℝ (Fin N)), IsFiniteMeasure (ν.restrict Ω) →
          IsPCapDiffuseOn p Ω ν →
          ∀ᵐ x ∂(ν.restrict Ω),
            Tendsto (fun n ↦ symmTruncEReal k (uSeq (φ n) x)) atTop (𝓝 (symmTruncEReal k (u x))) :=
  by
  obtain ⟨M_data, hM_nn, _, _, hμsP_bdd, hμsN_bdd, hTV⟩ :=
    exists_uniform_data_bounds hp1 hΩ hdSeq hdLim hf_weak hg_conv hg_bdd hμsPos hμsNeg
  have hEn : ∀ n {m : ℝ}, 0 < m →
      ∫ x in Ω, ‖renormGradTrunc (huSeq n) m x‖ ^ p ∂volume ≤ m * (3 * M_data) := fun n {m} hm ↦ by
    have hle := integral_norm_gradTrunc_rpow_le (huSeq n) hp1 hΩ hΩb (hTV n) hm
    exact hle.trans (mul_le_mul_of_nonneg_left (by linarith [hμsP_bdd n, hμsN_bdd n]) hm.le)
  obtain ⟨L⟩ := exists_gradConvLimit hp1 hpN hΩ hΩb huSeq hM_nn hμsP_bdd hμsN_bdd hTV
  obtain ⟨S⟩ := exists_strongTruncLimit hp1 hpN hΩ hΩb huSeq hM_nn hEn L hdLim hf_weak hg_conv
    hμsPos hμsNeg
  let D := toRenormLimit hp1 hΩ hΩb huSeq S hdLim hf_weak hg_conv
  have hlamP_narrow : TendstoNarrowOn Ω atTop (lamPos hp1 hΩ hΩb D) μsPos :=
    tendstoNarrowOn_lamPos hp1 hpN hΩ hΩb huSeq S hdLim hf_weak hg_conv hμsPos D rfl rfl
  have hlamN_narrow : TendstoNarrowOn Ω atTop (lamNeg hp1 hΩ hΩb D) μsNeg := by
    have hf_weak_neg : ∀ ψ : EuclideanSpace ℝ (Fin N) → ℝ, Measurable ψ →
        (∃ M : ℝ, ∀ x, |ψ x| ≤ M) →
        Tendsto (fun n ↦ ∫ x in Ω, (-fSeq n) x * ψ x ∂volume) atTop
          (𝓝 (∫ x in Ω, (-f) x * ψ x ∂volume)) := fun ψ hψm hψb ↦ by
      have h1 : ∀ n, ∫ x in Ω, (-fSeq n) x * ψ x ∂volume =
          -(∫ x in Ω, fSeq n x * ψ x ∂volume) := fun n ↦ by
        rw [← integral_neg]; exact integral_congr_ae (Eventually.of_forall fun x ↦ by simp)
      have h2 : ∫ x in Ω, (-f) x * ψ x ∂volume = -(∫ x in Ω, f x * ψ x ∂volume) := by
        rw [← integral_neg]; exact integral_congr_ae (Eventually.of_forall fun x ↦ by simp)
      simp_rw [h1, h2]
      exact (hf_weak ψ hψm hψb).neg
    have hg_conv_neg : Tendsto (fun n ↦ eLpNorm (fun x ↦ (-gSeq n) x - (-g) x)
        (ENNReal.ofReal (p / (p - 1))) (volume.restrict Ω)) atTop (𝓝 0) := by
      refine hg_conv.congr fun n ↦ ?_
      have heq : (fun x ↦ (-gSeq n) x - (-g) x) = -(fun x ↦ gSeq n x - g x) := by
        ext x; simp only [Pi.neg_apply]; abel_nf
      rw [heq, eLpNorm_neg]
    have hneg := tendstoNarrowOn_lamPos hp1 hpN hΩ hΩb
      (fun n ↦ isSignedRenormalizedPLaplaceSol_neg hp1 hΩ (huSeq n))
      (strongTruncLimitNeg S hp1 hΩ hΩb) (isSignedCapacityDecomp_neg hdLim)
      hf_weak_neg hg_conv_neg hμsNeg (D.neg hp1 hΩ) rfl rfl
    exact hneg
  refine ⟨S.φ, S.u, S.strictMono_φ, ?_, S.ae_tendsto_u,
    fun k hk ↦ ⟨S.tendsto_trunc_Lp k hk,
      ⟨fun n ↦ renormGradTrunc (huSeq (S.φ n)) k, S.gradTrunc k,
        fun n ↦ hasWeakDirichletGrad_renormGradTrunc (huSeq (S.φ n)) hk,
        S.hasWeakDirichletGrad_trunc k hk, S.tendsto_gradTrunc_Lp k hk⟩,
      S.ae_tendsto_trunc_diffuse k hk⟩⟩
  refine ⟨S.meas_u, hdLim, S.zero_compl_u, S.ae_finite_u,
    S.gradU, S.gradTrunc, lamPos hp1 hΩ hΩb D, lamNeg hp1 hΩ hΩb D,
    S.aestronglyMeasurable_gradU,
    fun k hk ↦ ⟨S.hasWeakDirichletGrad_trunc k hk, S.gradTrunc_ae k hk⟩,
    fun r hr1 hrN ↦ S.memLp_flux hr1.le hrN,
    fun k hk ↦ ⟨isFiniteMeasure_lamPos hp1 hΩ hΩb D hk,
      isFiniteMeasure_lamNeg hp1 hΩ hΩb D hk,
      isPCapDiffuseOn_lamPos hp1 hΩ hΩb D hk,
      isPCapDiffuseOn_lamNeg hp1 hΩ hΩb D hk,
      lamPos_compl_eq_zero hp1 hΩ hΩb D hk,
      lamNeg_compl_eq_zero hp1 hΩ hΩb D hk⟩,
    hlamP_narrow, hlamN_narrow,
    fun k hk φ gradPhi hφ ⟨M0, hM0⟩ ↦
      renormLimit_eq hp1 hΩ hΩb D hk hφ (le_max_right M0 0)
        (fun x ↦ (hM0 x).trans (le_max_left M0 0))⟩

end StabilitySection

end TauCeti.PDE
