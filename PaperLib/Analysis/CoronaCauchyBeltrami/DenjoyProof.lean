module

public import PaperLib.Analysis.CoronaCauchyBeltrami.CoronaAlgebra.Basic
public import PaperLib.Analysis.CoronaCauchyBeltrami.DenjoyCauchy

import PaperLib.Analysis.CoronaCauchyBeltrami.DenjoyCarleson
import PaperLib.Analysis.CoronaCauchyBeltrami.DenjoyExhaustion
import PaperLib.Analysis.CoronaCauchyBeltrami.DenjoyGluing
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Garnett–Jones Denjoy Corona Theorem

This module assembles the (under standard Lean axioms) Garnett–Jones proof of the corona theorem on
real Denjoy domains
$\mathbb{C} \setminus K$ ($K \subseteq \mathbb{R}$ compact and nonempty), instantiating
`garnettJones_denjoy_corona_real_of_embedding` with `Complex.Denjoy.denjoy_carleson_embedding`:

1. **Section 1 (`test_cauchyE_admissible`)**: For any mean-zero smooth compactly supported
   $\varphi : \mathbb{R} \to \mathbb{R}$ with $\mathrm{supp}(\varphi) \subseteq \mathrm{int}(E)$,
   the Cauchy transform $H = \mathcal{C}_E \varphi$ lies in $H^\infty(\mathbb{C} \setminus E)$,
   decays as $O(\|z\|^{-2})$, and has $L^2(\mathbb{R})$ boundary traces $H_\pm$ satisfying all
   hypotheses of `Complex.Denjoy.denjoy_glued_koszul_green`.
2. **Section 2 (`exists_skew_dual_carleson_rep`)**: Hahn–Banach (`exists_extension_norm_eq`)
   together with `Complex.Denjoy.exists_bdd_rep_of_strongDual_L1_prod` and skew-symmetrization
   extracts bounded measurable functions $\alpha_\pm^{j,k}$ representing the Koszul Carleson
   pairings on $H^\infty(\mathbb{C} \setminus E)$.
3. **Section 3 (`denjoy_corona_regular_realSymmetric`)**: Combining `denjoy_glued_koszul_green`,
   `integral_mul_riesz1D`, `exists_const_of_integral_contDiff_zero`,
   `cauchyE_norm_le_of_ae_boundary_le`, and `norm_le_of_ae_boundary_le` solves the real-symmetric
   corona problem on regular compact sets $E$ with $\mathrm{vol}(E) > 0$ and
   $\mathrm{vol}(\partial E) = 0$.
4. **Section 4 (`Complex.Denjoy.garnettJones_denjoy_corona_real_of_embedding`)**: Combining
   `denjoy_realSymmetric_reduction` and `denjoy_corona_of_regular` yields the full Denjoy corona
   theorem for all nonempty compact $K \subseteq \mathbb{R}$.
-/

open Set Metric Filter MeasureTheory PaperLib.Analysis.Complex Topology
open scoped ENNReal NNReal Real ContDiff

namespace Complex.Denjoy

/-! ### Helper Lemmas -/

private lemma mem_compl_ofReal_conj_iff {E : Set ℝ} {z : ℂ} :
    starRingEnd ℂ z ∈ (Complex.ofReal '' E)ᶜ ↔ z ∈ (Complex.ofReal '' E)ᶜ := by
  constructor <;> intro hz ⟨t, ht, htz⟩
  · exact hz ⟨t, ht, by simpa using congrArg (starRingEnd ℂ) htz⟩
  · exact hz ⟨t, ht, by simpa using congrArg (starRingEnd ℂ) htz⟩

private lemma differentiableOn_conjReflect {E : Set ℝ} {H : ℂ → ℂ}
    (hH : DifferentiableOn ℂ H (Complex.ofReal '' E)ᶜ) :
    DifferentiableOn ℂ (fun z ↦ starRingEnd ℂ (H (starRingEnd ℂ z))) (Complex.ofReal '' E)ᶜ := by
  set Ω : Set ℂ := (Complex.ofReal '' E)ᶜ
  intro z hz
  have hzc : starRingEnd ℂ z ∈ Ω := mem_compl_ofReal_conj_iff.mpr hz
  have hlim := hasDerivWithinAt_iff_tendsto_slope.mp (hH (starRingEnd ℂ z) hzc).hasDerivWithinAt
  have hmap : Tendsto (fun w : ℂ ↦ starRingEnd ℂ w)
      (𝓝[Ω \ {z}] z) (𝓝[Ω \ {starRingEnd ℂ z}] (starRingEnd ℂ z)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (Complex.continuous_conj.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) ?_
    refine eventually_nhdsWithin_iff.mpr (.of_forall fun w ⟨hwΩ, hwne⟩ ↦
      ⟨mem_compl_ofReal_conj_iff.mpr hwΩ, fun h ↦
        hwne (by simpa using congrArg (starRingEnd ℂ) h)⟩)
  have hcomp : Tendsto (slope (fun w ↦ starRingEnd ℂ (H (starRingEnd ℂ w))) z)
      (𝓝[Ω \ {z}] z) (𝓝 (starRingEnd ℂ (derivWithin H Ω (starRingEnd ℂ z)))) := by
    refine ((Complex.continuous_conj.continuousAt.tendsto.comp hlim).comp hmap).congr fun w ↦ ?_
    simp only [Function.comp_apply, slope_def_field, map_div₀, map_sub, starRingEnd_self_apply]
  exact (hasDerivWithinAt_iff_tendsto_slope.mpr hcomp).differentiableWithinAt

private lemma isBoundedHolomorphicOn_conjReflect {E : Set ℝ} {H : ℂ → ℂ}
    (hH : IsBoundedHolomorphicOn (Complex.ofReal '' E)ᶜ H) :
    IsBoundedHolomorphicOn (Complex.ofReal '' E)ᶜ
      (fun z ↦ starRingEnd ℂ (H (starRingEnd ℂ z))) := by
  rcases hH with ⟨hd, M, hM, hMb⟩
  exact ⟨differentiableOn_conjReflect hd, M, hM, fun z hz ↦ by
    rw [RCLike.norm_conj]; exact hMb _ (mem_compl_ofReal_conj_iff.mpr hz)⟩

private lemma hasL2BoundaryValues_congr_hol {E : Set ℝ} {H₁ H₂ : ℂ → ℂ}
    {Hp Hm : ℝ → ℂ} (heq : ∀ z ∈ (Complex.ofReal '' E)ᶜ, H₁ z = H₂ z)
    (h1 : HasL2BoundaryValues E H₁ Hp Hm) :
    HasL2BoundaryValues E H₂ Hp Hm := by
  obtain ⟨c, φ, hmem, hrep, hp, hm⟩ := (hasL2BoundaryValues_def ..).1 h1
  exact (hasL2BoundaryValues_def ..).2 ⟨c, φ, hmem, fun z hz ↦ (heq z hz).symm.trans (hrep z hz),
    hp, hm⟩

private lemma hasL2BoundaryValues_finset_sum {ι : Type*} {E : Set ℝ} (hE : IsCompact E)
    (s : Finset ι) (H : ι → ℂ → ℂ) (Hp Hm : ι → ℝ → ℂ)
    (hbv : ∀ i ∈ s, HasL2BoundaryValues E (H i) (Hp i) (Hm i)) :
    HasL2BoundaryValues E (fun z ↦ ∑ i ∈ s, H i z)
      (fun x ↦ ∑ i ∈ s, Hp i x) (fun x ↦ ∑ i ∈ s, Hm i x) := by
  induction s using Finset.cons_induction with
  | empty => simpa using hasL2BoundaryValues_const E 0
  | cons a s ha ih =>
    have hsum : ∀ (f : ι → ℂ), ∑ i ∈ Finset.cons a s ha, f i = f a + ∑ i ∈ s, f i := fun f ↦
      Finset.sum_cons ha
    simp_rw [hsum]
    exact hasL2BoundaryValues_add hE (hbv a (Finset.mem_cons_self a s))
      (ih fun i hi ↦ hbv i (Finset.mem_cons_of_mem hi))

private lemma hasL2BoundaryValues_memLp_restrict {E : Set ℝ} (hE : IsCompact E)
    {H : ℂ → ℂ} {Hp Hm : ℝ → ℂ}
    (hH : IsBoundedHolomorphicOn (Complex.ofReal '' E)ᶜ H)
    (hbv : HasL2BoundaryValues E H Hp Hm) :
    MemLp Hp 2 (volume.restrict E) ∧ MemLp Hm 2 (volume.restrict E) ∧
    MemLp Hp 1 (volume.restrict E) ∧ MemLp Hm 1 (volume.restrict E) := by
  obtain ⟨M, hM, hHM⟩ := hH.exists_norm_le
  obtain ⟨c, φ, hmem, _, hp_ae, hm_ae⟩ := (hasL2BoundaryValues_def ..).1 hbv
  have hfin : IsFiniteMeasure (volume.restrict E) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hE.measure_lt_top⟩
  have hbd_ae := hasL2BoundaryValues_ae_norm_le hE hbv hHM
  have haesm_p : AEStronglyMeasurable Hp (volume.restrict E) := by
    have h1 : AEStronglyMeasurable
        (fun x ↦ c + (1 / 2 : ℂ) * E.indicator φ x +
          (Complex.I / 2) * hilbertTransform1D (hmem.toLp _) x)
        volume :=
      (aestronglyMeasurable_const.add (hmem.aestronglyMeasurable.const_mul _)).add
        ((Lp.aestronglyMeasurable _).const_mul _)
    exact (h1.congr (hp_ae.mono fun _ h ↦ h.symm)).restrict
  have haesm_m : AEStronglyMeasurable Hm (volume.restrict E) := by
    have h1 : AEStronglyMeasurable
        (fun x ↦ c - (1 / 2 : ℂ) * E.indicator φ x +
          (Complex.I / 2) * hilbertTransform1D (hmem.toLp _) x)
        volume :=
      (aestronglyMeasurable_const.sub (hmem.aestronglyMeasurable.const_mul _)).add
        ((Lp.aestronglyMeasurable _).const_mul _)
    exact (h1.congr (hm_ae.mono fun _ h ↦ h.symm)).restrict
  have hbd_p : ∀ᵐ x ∂(volume.restrict E), ‖Hp x‖ ≤ M :=
    (ae_restrict_of_ae hbd_ae).mono fun _ h ↦ h.1
  have hbd_m : ∀ᵐ x ∂(volume.restrict E), ‖Hm x‖ ≤ M :=
    (ae_restrict_of_ae hbd_ae).mono fun _ h ↦ h.2
  exact ⟨MemLp.of_bound haesm_p M hbd_p, MemLp.of_bound haesm_m M hbd_m,
    MemLp.of_bound haesm_p M hbd_p, MemLp.of_bound haesm_m M hbd_m⟩

private lemma exists_bound_of_continuous_hasCompactSupport {ψ : ℝ → ℝ}
    (hψc : Continuous ψ) (hψcs : HasCompactSupport ψ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x : ℝ, |ψ x| ≤ B := by
  obtain ⟨B, hB⟩ := (hψcs.image hψc.norm).isBounded.subset_closedBall (0 : ℝ)
  refine ⟨max B 0, le_max_right _ _, fun x ↦ ?_⟩
  by_cases hx : x ∈ tsupport ψ
  · have h1 := hB ⟨x, hx, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_of_nonneg (norm_nonneg _),
      Real.norm_eq_abs] at h1
    exact h1.trans (le_max_left _ _)
  · rw [image_eq_zero_of_notMem_tsupport hx, abs_zero]; exact le_max_right _ _

private lemma norm_Lp_one_eq_integral_norm {E : Set ℝ} {u : Lp ℂ 1 (volume.restrict E)}
    {h : ℝ → ℂ} (heq : (u : ℝ → ℂ) =ᵐ[volume.restrict E] h) :
    ∫ x in E, ‖h x‖ = ‖u‖ := by
  have hu_int : Integrable (fun x ↦ ‖(u : ℝ → ℂ) x‖) (volume.restrict E) :=
    (memLp_one_iff_integrable.mp (Lp.memLp u)).norm
  have hcongr : ∫ x in E, ‖h x‖ = ∫ x in E, ‖(u : ℝ → ℂ) x‖ :=
    integral_congr_ae (heq.symm.mono fun _ hx ↦ congrArg norm hx)
  rw [hcongr, Lp.norm_def, eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable u),
    integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ norm_nonneg _)
      hu_int.aestronglyMeasurable]
  congr 1
  exact lintegral_congr fun x ↦ ofReal_norm _

/-! ### Section 1: Admissibility of Smooth Test Cauchy Transforms -/

private lemma intervalIntegral_inv_sub_complex_bound {A : ℝ} (hA : 1 ≤ A) {z : ℂ}
    (hz_im : z.im ≠ 0) (hz_re_le : |z.re| ≤ A - 1) (hz_im_le : |z.im| ≤ 1) :
    ‖∫ t in (-A)..A, ((t : ℂ) - z)⁻¹‖ ≤ Real.log ((2 * A) ^ 2 + 1) + Real.pi := by
  have hden_pos : ∀ t : ℝ, 0 < (t - z.re) ^ 2 + z.im ^ 2 := fun t ↦
    add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hz_im)
  have hsplit : ∀ t : ℝ, ((t : ℂ) - z)⁻¹ =
      (((t - z.re) / ((t - z.re) ^ 2 + z.im ^ 2) : ℝ) : ℂ) +
      Complex.I * ((z.im / ((t - z.re) ^ 2 + z.im ^ 2) : ℝ) : ℂ) := fun t ↦ by
    symm
    refine eq_inv_of_mul_eq_one_right ?_
    have hden_ne : (t - z.re) ^ 2 + z.im ^ 2 ≠ 0 := (hden_pos t).ne'
    apply Complex.ext
    · simp only [Complex.mul_re, Complex.sub_re, Complex.ofReal_re, Complex.add_re,
        Complex.I_re, Complex.I_im, Complex.ofReal_im, Complex.sub_im, Complex.add_im,
        Complex.mul_im, Complex.one_re, zero_mul, sub_zero, zero_sub, mul_zero, add_zero, one_mul]
      field_simp [hden_ne]; ring
    · simp only [Complex.mul_im, Complex.sub_re, Complex.ofReal_re, Complex.add_re,
        Complex.I_re, Complex.I_im, Complex.ofReal_im, Complex.sub_im, Complex.add_im,
        Complex.mul_re, Complex.one_im, zero_mul, sub_zero, zero_sub, mul_zero, add_zero, one_mul]
      field_simp [hden_ne]; ring
  have hre_cont : Continuous (fun t : ℝ ↦ (t - z.re) / ((t - z.re) ^ 2 + z.im ^ 2)) :=
    (continuous_id.sub continuous_const).div
      (((continuous_id.sub continuous_const).pow 2).add continuous_const)
      fun t ↦ (hden_pos t).ne'
  have him_cont : Continuous (fun t : ℝ ↦ z.im / ((t - z.re) ^ 2 + z.im ^ 2)) :=
    continuous_const.div
      (((continuous_id.sub continuous_const).pow 2).add continuous_const)
      fun t ↦ (hden_pos t).ne'
  have hre_int : IntervalIntegrable
      (fun t : ℝ ↦ (((t - z.re) / ((t - z.re) ^ 2 + z.im ^ 2) : ℝ) : ℂ)) volume (-A) A :=
    (Complex.continuous_ofReal.comp hre_cont).intervalIntegrable _ _
  have him_int : IntervalIntegrable
      (fun t : ℝ ↦ Complex.I * ((z.im / ((t - z.re) ^ 2 + z.im ^ 2) : ℝ) : ℂ)) volume (-A) A :=
    (continuous_const.mul (Complex.continuous_ofReal.comp him_cont)).intervalIntegrable _ _
  have hint_eq : ∫ t in (-A)..A, ((t : ℂ) - z)⁻¹ =
      ((∫ t in (-A)..A, (t - z.re) / ((t - z.re) ^ 2 + z.im ^ 2) : ℝ) : ℂ) +
      Complex.I * ((∫ t in (-A)..A, z.im / ((t - z.re) ^ 2 + z.im ^ 2) : ℝ) : ℂ) := by
    simp_rw [hsplit]
    rw [intervalIntegral.integral_add hre_int him_int, intervalIntegral.integral_const_mul]
    congr 1
    · exact Complex.ofRealCLM.intervalIntegral_comp_comm (hre_cont.intervalIntegrable _ _)
    · congr 1
      exact Complex.ofRealCLM.intervalIntegral_comp_comm (him_cont.intervalIntegrable _ _)
  -- Real part via FTC on F(t) = (1/2) * log((t - z.re)² + z.im²)
  have hre_bound : |∫ t in (-A)..A, (t - z.re) / ((t - z.re) ^ 2 + z.im ^ 2)| ≤
      Real.log ((2 * A) ^ 2 + 1) := by
    let F : ℝ → ℝ := fun t ↦ (1 / 2 : ℝ) * Real.log ((t - z.re) ^ 2 + z.im ^ 2)
    have hderiv : ∀ t ∈ uIcc (-A) A, HasDerivAt F ((t - z.re) / ((t - z.re) ^ 2 + z.im ^ 2)) t :=
      fun t _ ↦ by
        have h1 : HasDerivAt (fun s : ℝ ↦ (s - z.re) ^ 2 + z.im ^ 2) (2 * (t - z.re)) t := by
          simpa using (((hasDerivAt_id t).sub_const z.re).pow 2).add_const (z.im ^ 2)
        have h2 := (h1.log (hden_pos t).ne').const_mul (1 / 2 : ℝ)
        convert h2 using 1
        field_simp
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (hre_cont.intervalIntegrable _ _)
    rw [hftc]
    have hre_lo : -A + 1 ≤ z.re := by linarith [(abs_le.mp hz_re_le).1]
    have hre_hi : z.re ≤ A - 1 := (abs_le.mp hz_re_le).2
    have him_sq : z.im ^ 2 ≤ 1 := by
      rw [← sq_abs]; nlinarith [abs_nonneg z.im]
    have h1_lo : 1 ≤ (A - z.re) ^ 2 + z.im ^ 2 := by nlinarith [sq_nonneg z.im]
    have h1_hi : (A - z.re) ^ 2 + z.im ^ 2 ≤ (2 * A) ^ 2 + 1 := by nlinarith
    have h2_lo : 1 ≤ (-A - z.re) ^ 2 + z.im ^ 2 := by nlinarith [sq_nonneg z.im]
    have h2_hi : (-A - z.re) ^ 2 + z.im ^ 2 ≤ (2 * A) ^ 2 + 1 := by nlinarith
    have hlog1_nn : 0 ≤ Real.log ((A - z.re) ^ 2 + z.im ^ 2) := Real.log_nonneg h1_lo
    have hlog2_nn : 0 ≤ Real.log ((-A - z.re) ^ 2 + z.im ^ 2) := Real.log_nonneg h2_lo
    have hlog1_le : Real.log ((A - z.re) ^ 2 + z.im ^ 2) ≤ Real.log ((2 * A) ^ 2 + 1) :=
      Real.log_le_log (by linarith) h1_hi
    have hlog2_le : Real.log ((-A - z.re) ^ 2 + z.im ^ 2) ≤ Real.log ((2 * A) ^ 2 + 1) :=
      Real.log_le_log (by linarith) h2_hi
    dsimp only [F]
    rw [abs_le]
    constructor <;> linarith
  -- Imaginary part via Poisson kernel total mass = 1
  have him_bound : |∫ t in (-A)..A, z.im / ((t - z.re) ^ 2 + z.im ^ 2)| ≤ Real.pi := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    set w : ℂ := (z.re : ℂ) + ((|z.im| : ℝ) : ℂ) * Complex.I
    have hw_im : 0 < w.im := by
      have him : w.im = |z.im| := by simp [w]
      rw [him]; exact abs_pos.mpr hz_im
    have hpk_int : Integrable (fun t : ℝ ↦ Real.pi * poissonKernelUHP w t) volume :=
      (integrable_poissonKernelUHP hw_im).const_mul Real.pi
    have hpk_eq : ∀ t : ℝ, Real.pi * poissonKernelUHP w t =
        |z.im| / ((t - z.re) ^ 2 + z.im ^ 2) := fun t ↦ by
      rw [poissonKernelUHP_def]
      have hre : w.re = z.re := by simp [w]
      have him : w.im = |z.im| := by simp [w]
      rw [hre, him, sq_abs, show (z.re - t) ^ 2 = (t - z.re) ^ 2 by ring]
      field_simp [Real.pi_ne_zero]
    have hpk_mass : ∫ t : ℝ, |z.im| / ((t - z.re) ^ 2 + z.im ^ 2) = Real.pi := by
      simp_rw [← hpk_eq]
      rw [integral_const_mul, integral_poissonKernelUHP hw_im, mul_one]
    have hnorm_le : ‖∫ t in Set.Ioc (-A) A, z.im / ((t - z.re) ^ 2 + z.im ^ 2)‖ ≤
        ∫ t in Set.Ioc (-A) A, |z.im| / ((t - z.re) ^ 2 + z.im ^ 2) := by
      refine (norm_integral_le_integral_norm _).trans_eq ?_
      refine integral_congr_ae (.of_forall fun t ↦ ?_)
      dsimp only
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (hden_pos t)]
    have hmono : ∫ t in Set.Ioc (-A) A, |z.im| / ((t - z.re) ^ 2 + z.im ^ 2) ≤
        ∫ t : ℝ, |z.im| / ((t - z.re) ^ 2 + z.im ^ 2) := by
      refine setIntegral_le_integral (hpk_int.congr (.of_forall hpk_eq)) ?_
      exact .of_forall fun t ↦ div_nonneg (abs_nonneg _) (hden_pos t).le
    rw [← Real.norm_eq_abs]
    exact hnorm_le.trans (hmono.trans_eq hpk_mass)
  rw [hint_eq]
  calc ‖((∫ t in (-A)..A, (t - z.re) / ((t - z.re) ^ 2 + z.im ^ 2) : ℝ) : ℂ) +
          Complex.I * ((∫ t in (-A)..A, z.im / ((t - z.re) ^ 2 + z.im ^ 2) : ℝ) : ℂ)‖
      ≤ ‖((∫ t in (-A)..A, (t - z.re) / ((t - z.re) ^ 2 + z.im ^ 2) : ℝ) : ℂ)‖ +
          ‖Complex.I * ((∫ t in (-A)..A, z.im / ((t - z.re) ^ 2 + z.im ^ 2) : ℝ) : ℂ)‖ :=
        norm_add_le _ _
    _ = |∫ t in (-A)..A, (t - z.re) / ((t - z.re) ^ 2 + z.im ^ 2)| +
          |∫ t in (-A)..A, z.im / ((t - z.re) ^ 2 + z.im ^ 2)| := by
        rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs]
    _ ≤ Real.log ((2 * A) ^ 2 + 1) + Real.pi := add_le_add hre_bound him_bound

private lemma test_cauchyE_admissible {E : Set ℝ} (hE : IsCompact E)
    {φ : ℝ → ℝ} (hφ_diff : ContDiff ℝ (⊤ : ℕ∞) φ) (hφ_supp : HasCompactSupport φ)
    (hφ_sub : tsupport φ ⊆ interior E) (hφ_zero : ∫ x : ℝ, φ x = 0) :
    let φC : ℝ → ℂ := fun t ↦ (φ t : ℂ)
    ∃ (hmem : MemLp (E.indicator φC) 2 (volume : Measure ℝ)),
      let H := cauchyE E φC
      let H_plus : ℝ → ℂ := fun x ↦
        (1 / 2 : ℂ) * E.indicator φC x + (Complex.I / 2) * hilbertTransform1D (hmem.toLp _) x
      let H_minus : ℝ → ℂ := fun x ↦
        -(1 / 2 : ℂ) * E.indicator φC x + (Complex.I / 2) * hilbertTransform1D (hmem.toLp _) x
      IsBoundedHolomorphicOn (Complex.ofReal '' E)ᶜ H ∧
      (∃ C_H R_H : ℝ, ∀ z : ℂ, R_H ≤ ‖z‖ → ‖H z‖ ≤ C_H / ‖z‖ ^ 2) ∧
      HasL2BoundaryValues E H H_plus H_minus ∧
      MemLp H_plus 2 volume ∧ MemLp H_minus 2 volume ∧
      H_plus =ᵐ[volume.restrict Eᶜ] H_minus ∧
      Tendsto (fun y : ℝ ↦ ∫ x : ℝ, ‖H ((x : ℂ) + (y : ℂ) * Complex.I) - H_plus x‖ ^ 2)
        (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
      Tendsto (fun y : ℝ ↦ ∫ x : ℝ, ‖H ((x : ℂ) - (y : ℂ) * Complex.I) - H_minus x‖ ^ 2)
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  intro φC
  have hφ_cont : Continuous φ := hφ_diff.continuous
  have hφ_zero_compl : ∀ t ∉ E, φ t = 0 := fun t ht ↦
    image_eq_zero_of_notMem_tsupport fun hts ↦ ht (interior_subset (hφ_sub hts))
  have hφC_ind : E.indicator φC = φC := by
    ext t; by_cases ht : t ∈ E
    · exact Set.indicator_of_mem ht _
    · rw [Set.indicator_of_notMem ht]; simp [φC, hφ_zero_compl t ht]
  obtain ⟨M_φ, hMφ_nn, hMφ_bd⟩ := exists_bound_of_continuous_hasCompactSupport hφ_cont hφ_supp
  have hdφ_cont : Continuous (deriv φ) := hφ_diff.continuous_deriv (by simp)
  have hdφ_supp : HasCompactSupport (deriv φ) :=
    hφ_supp.of_isClosed_subset (isClosed_tsupport _) tsupport_deriv_subset
  obtain ⟨L, hL_nn, hL_bd⟩ := exists_bound_of_continuous_hasCompactSupport hdφ_cont hdφ_supp
  have hφ_lip : ∀ s t : ℝ, |φ s - φ t| ≤ L * |s - t| := fun s t ↦ by
    have hdiff : ∀ x ∈ (Set.univ : Set ℝ), DifferentiableAt ℝ φ x := fun x _ ↦
      (hφ_diff.differentiable (by simp)).differentiableAt
    simpa [Real.norm_eq_abs] using convex_univ.norm_image_sub_le_of_norm_deriv_le hdiff
      (fun x _ ↦ by simpa [Real.norm_eq_abs] using hL_bd x) (Set.mem_univ t) (Set.mem_univ s)
  have hφC_int : IntegrableOn φC E volume :=
    ((Complex.continuous_ofReal.comp hφ_cont).integrable_of_hasCompactSupport
      (hφ_supp.comp_left Complex.ofReal_zero)).integrableOn
  have hmem : MemLp (E.indicator φC) 2 (volume : Measure ℝ) := by
    rw [hφC_ind]
    exact (Complex.continuous_ofReal.comp hφ_cont).memLp_of_hasCompactSupport
      (hφ_supp.comp_left Complex.ofReal_zero)
  have hbv_test : HasL2BoundaryValues E (cauchyE E φC)
      (fun x ↦ (1 / 2 : ℂ) * E.indicator φC x +
        (Complex.I / 2) * hilbertTransform1D (hmem.toLp _) x)
      (fun x ↦ -(1 / 2 : ℂ) * E.indicator φC x +
        (Complex.I / 2) * hilbertTransform1D (hmem.toLp _) x) :=
    (hasL2BoundaryValues_def ..).2 ⟨0, φC, hmem, fun _ _ ↦ by ring,
      .of_forall fun _ ↦ by ring, .of_forall fun _ ↦ by ring⟩
  refine ⟨hmem, ?_, ?_, hbv_test, ?_, ?_, hasL2BoundaryValues_ae_eq_compl hE hbv_test,
    tendsto_L2_upper_of_hasL2BoundaryValues hE hbv_test,
    tendsto_L2_lower_of_hasL2BoundaryValues hE hbv_test⟩
  · -- IsBoundedHolomorphicOn (ofReal '' E)ᶜ H
    refine ⟨differentiableOn_cauchyE hE hφC_int, ?_⟩
    obtain ⟨R₀, hR₀⟩ := hE.isBounded.subset_closedBall (0 : ℝ)
    set R : ℝ := max R₀ 0
    have hR_nn : 0 ≤ R := le_max_right _ _
    have hE_leR : ∀ t ∈ E, |t| ≤ R := fun t ht ↦ by
      have h1 := hR₀ ht
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at h1
      exact h1.trans (le_max_left _ _)
    set A : ℝ := R + 1
    have hA_ge1 : 1 ≤ A := by linarith
    obtain ⟨δ, hδ_pos, hthick⟩ := hφ_supp.exists_thickening_subset_open isOpen_interior hφ_sub
    set d : ℝ := min δ 1
    have hd_pos : 0 < d := lt_min hδ_pos zero_lt_one
    have hd_le1 : d ≤ 1 := min_le_right _ _
    have hdist_Ec : ∀ t ∈ tsupport φ, ∀ s ∈ Eᶜ, d ≤ |t - s| := fun t ht s hs ↦ by
      by_contra hlt; push Not at hlt
      have hmem_th : s ∈ Metric.thickening δ (tsupport φ) :=
        Metric.mem_thickening_iff.mpr ⟨t, ht, by
          rw [Real.dist_eq, abs_sub_comm]; exact hlt.trans_le (min_le_left _ _)⟩
      exact hs (interior_subset (hthick hmem_th))
    set B₁ : ℝ := (2 / d) * ∫ t in E, |φ t|
    set B₂ : ℝ := 2 * A * L + M_φ * (Real.log ((2 * A) ^ 2 + 1) + Real.pi)
    set M_H : ℝ := (1 / (2 * Real.pi)) * max B₁ B₂
    have hB₁_nn : 0 ≤ B₁ := mul_nonneg (by positivity) (setIntegral_nonneg hE.measurableSet
      fun _ _ ↦ abs_nonneg _)
    have hM_H_nn : 0 ≤ M_H := mul_nonneg (by positivity) (le_trans hB₁_nn (le_max_left _ _))
    refine ⟨M_H, hM_H_nn, fun z hz ↦ ?_⟩
    rw [cauchyE_def, norm_mul, norm_div, norm_one, norm_mul, norm_mul, Complex.norm_ofNat,
      Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    by_cases hfar : ∀ t ∈ tsupport φ, d / 2 ≤ ‖(t : ℂ) - z‖
    · refine (norm_integral_le_integral_norm _).trans ?_
      have hdom : IntegrableOn (fun t : ℝ ↦ (2 / d) * |φ t|) E volume :=
        (hφ_cont.abs.integrable_of_hasCompactSupport
          (hφ_supp.comp_left abs_zero)).integrableOn.const_mul (2 / d)
      have hpt : ∀ t ∈ E, ‖φC t / ((t : ℂ) - z)‖ ≤ (2 / d) * |φ t| := fun t _ ↦ by
        by_cases hts : t ∈ tsupport φ
        · have hge := hfar t hts
          rw [norm_div, Complex.norm_real, Real.norm_eq_abs, div_eq_mul_inv, mul_comm]
          exact mul_le_mul_of_nonneg_right
            ((inv_le_inv₀ (by linarith) (by positivity)).mpr hge |>.trans_eq (by field_simp))
            (abs_nonneg _)
        · simp [φC, image_eq_zero_of_notMem_tsupport hts]
      exact (setIntegral_mono_on (by
        have hcont : ContinuousOn (fun t : ℝ ↦ ‖φC t / ((t : ℂ) - z)‖) E :=
          ((Complex.continuous_ofReal.comp hφ_cont).continuousOn.div
            (Complex.continuous_ofReal.continuousOn.sub continuousOn_const)
            fun t ht h0 ↦ hz ⟨t, ht, sub_eq_zero.mp h0⟩).norm
        exact hcont.integrableOn_compact hE) hdom hE.measurableSet hpt).trans
        (by rw [integral_const_mul]; exact le_max_left _ _)
    · push Not at hfar
      obtain ⟨t₀, ht₀, hlt₀⟩ := hfar
      have hzre_E : z.re ∈ E := by
        by_contra hnot
        have hge := hdist_Ec t₀ ht₀ z.re hnot
        have hle : |t₀ - z.re| ≤ ‖(t₀ : ℂ) - z‖ := by
          simpa using Complex.abs_re_le_norm ((t₀ : ℂ) - z)
        linarith
      have hzim_ne : z.im ≠ 0 := fun h0 ↦
        hz ⟨z.re, hzre_E, Complex.ext (by simp) (by simp [h0])⟩
      have hzim_le : |z.im| ≤ 1 := by
        have h1 : |z.im| ≤ ‖(t₀ : ℂ) - z‖ := by
          simpa [abs_neg] using Complex.abs_im_le_norm ((t₀ : ℂ) - z)
        linarith
      have hzre_le : |z.re| ≤ A - 1 := by simpa [A] using hE_leR z.re hzre_E
      have hE_sub_Ioc : E ⊆ Set.Ioc (-A) A := fun t ht ↦ by
        have hab := abs_le.mp (hE_leR t ht)
        exact ⟨by linarith, by linarith⟩
      have hrew : ∫ t in E, φC t / ((t : ℂ) - z) = ∫ t in (-A)..A, φC t / ((t : ℂ) - z) := by
        rw [intervalIntegral.integral_of_le (by linarith),
          setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ by
            simp [φC, hφ_zero_compl t ht],
          ← setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ by
            simp [φC, hφ_zero_compl t (fun htE ↦ ht (hE_sub_Ioc htE))]]
      rw [hrew]
      have hne_all : ∀ t : ℝ, (t : ℂ) - z ≠ 0 := fun t h0 ↦
        hzim_ne (by simpa using congrArg Complex.im h0)
      have hdiff_cont : Continuous (fun t : ℝ ↦ ((φ t - φ z.re : ℝ) : ℂ) / ((t : ℂ) - z)) :=
        (Complex.continuous_ofReal.comp (hφ_cont.sub continuous_const)).div
          (Complex.continuous_ofReal.sub continuous_const) hne_all
      have hinv_cont : Continuous (fun t : ℝ ↦ ((t : ℂ) - z)⁻¹) :=
        (Complex.continuous_ofReal.sub continuous_const).inv₀ hne_all
      have hsplit_int : ∫ t in (-A)..A, φC t / ((t : ℂ) - z) =
          (∫ t in (-A)..A, ((φ t - φ z.re : ℝ) : ℂ) / ((t : ℂ) - z)) +
          (φ z.re : ℂ) * ∫ t in (-A)..A, ((t : ℂ) - z)⁻¹ := by
        have hpt : ∀ t : ℝ, φC t / ((t : ℂ) - z) =
            ((φ t - φ z.re : ℝ) : ℂ) / ((t : ℂ) - z) + (φ z.re : ℂ) * ((t : ℂ) - z)⁻¹ :=
          fun t ↦ by dsimp only [φC]; push_cast; ring
        simp_rw [hpt]
        rw [intervalIntegral.integral_add (hdiff_cont.intervalIntegrable _ _)
          ((hinv_cont.intervalIntegrable _ _).const_mul (φ z.re : ℂ)),
          intervalIntegral.integral_const_mul]
      rw [hsplit_int]
      have hpart1 : ‖∫ t in (-A)..A, ((φ t - φ z.re : ℝ) : ℂ) / ((t : ℂ) - z)‖ ≤ 2 * A * L := by
        refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := L) fun t _ ↦ ?_).trans_eq
          (by rw [sub_neg_eq_add, abs_of_nonneg (by linarith)]; ring)
        rw [norm_div, Complex.norm_real, Real.norm_eq_abs]
        have hden : |t - z.re| ≤ ‖(t : ℂ) - z‖ := by
          simpa using Complex.abs_re_le_norm ((t : ℂ) - z)
        have hpos : 0 < ‖(t : ℂ) - z‖ := norm_pos_iff.mpr (hne_all t)
        rw [div_le_iff₀ hpos]
        exact (hφ_lip t z.re).trans (mul_le_mul_of_nonneg_left hden hL_nn)
      have hpart2 : ‖(φ z.re : ℂ) * ∫ t in (-A)..A, ((t : ℂ) - z)⁻¹‖ ≤
          M_φ * (Real.log ((2 * A) ^ 2 + 1) + Real.pi) := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul (hMφ_bd z.re)
          (intervalIntegral_inv_sub_complex_bound hA_ge1 hzim_ne hzre_le hzim_le)
          (norm_nonneg _) hMφ_nn
      exact ((norm_add_le _ _).trans (add_le_add hpart1 hpart2)).trans (le_max_right _ _)
  · -- O(1/‖z‖²) decay
    obtain ⟨R₀, hR₀⟩ := hE.isBounded.subset_closedBall (0 : ℝ)
    set R : ℝ := max R₀ 1
    have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hE_leR : ∀ t ∈ E, |t| ≤ R := fun t ht ↦ by
      have h1 := hR₀ ht
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at h1
      exact h1.trans (le_max_left _ _)
    refine ⟨(2 * M_φ * R * volume.real E) / (2 * Real.pi), 2 * R, fun z hz ↦ ?_⟩
    have hz_pos : 0 < ‖z‖ := lt_of_lt_of_le (by linarith) hz
    have hz_ne : z ≠ 0 := norm_pos_iff.mp hz_pos
    have hsub_ge : ∀ t ∈ E, ‖z‖ / 2 ≤ ‖(t : ℂ) - z‖ := fun t ht ↦ by
      have ht_le : ‖(t : ℂ)‖ ≤ R := by rw [Complex.norm_real, Real.norm_eq_abs]; exact hE_leR t ht
      have h1 : ‖z‖ - ‖(t : ℂ)‖ ≤ ‖(t : ℂ) - z‖ := by
        simpa [norm_sub_rev] using norm_sub_norm_le z (t : ℂ)
      linarith
    have hint_zero : ∫ t in E, φC t = 0 := by
      have h1 : ∫ t in E, φC t = ((∫ t in E, φ t : ℝ) : ℂ) :=
        Complex.ofRealCLM.integral_comp_comm
          (hφ_cont.integrable_of_hasCompactSupport hφ_supp).integrableOn
      rw [h1, setIntegral_eq_integral_of_forall_compl_eq_zero hφ_zero_compl, hφ_zero,
        Complex.ofReal_zero]
    have hcancel : ∫ t in E, φC t / ((t : ℂ) - z) =
        ∫ t in E, φC t * (t : ℂ) / (z * ((t : ℂ) - z)) := by
      have h1 : ∫ t in E, φC t / z = 0 := by rw [integral_div, hint_zero, zero_div]
      have h2 : IntegrableOn (fun t : ℝ ↦ φC t / ((t : ℂ) - z)) E volume :=
        ((Complex.continuous_ofReal.comp hφ_cont).continuousOn.div
          (Complex.continuous_ofReal.continuousOn.sub continuousOn_const)
          fun t ht h0 ↦ by
            have h0' : (t : ℂ) - z = 0 := h0
            have hge := hsub_ge t ht
            rw [h0', norm_zero] at hge; linarith).integrableOn_compact hE
      rw [← add_zero (∫ t in E, φC t / ((t : ℂ) - z)), ← h1,
        ← integral_add h2 (hφC_int.div_const z)]
      refine setIntegral_congr_fun hE.measurableSet fun t ht ↦ ?_
      have htz_ne : (t : ℂ) - z ≠ 0 := fun h0 ↦ by
        have hge := hsub_ge t ht; rw [h0, norm_zero] at hge; linarith
      field_simp [hz_ne, htz_ne]; ring
    rw [cauchyE_def, hcancel, norm_mul, norm_div, norm_one, norm_mul, norm_mul, Complex.norm_ofNat,
      Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
    have hbound_int : ‖∫ t in E, φC t * (t : ℂ) / (z * ((t : ℂ) - z))‖ ≤
        (2 * M_φ * R / ‖z‖ ^ 2) * volume.real E := by
      refine norm_setIntegral_le_of_norm_le_const (C := 2 * M_φ * R / ‖z‖ ^ 2)
        hE.measure_lt_top fun t ht ↦ ?_
      rw [norm_div, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs]
      have hden_ge : ‖z‖ ^ 2 / 2 ≤ ‖z‖ * ‖(t : ℂ) - z‖ := by
        nlinarith [hsub_ge t ht]
      have hnum_le : |φ t| * |t| ≤ M_φ * R :=
        mul_le_mul (hMφ_bd t) (hE_leR t ht) (abs_nonneg _) hMφ_nn
      calc |φ t| * |t| / (‖z‖ * ‖(t : ℂ) - z‖)
          ≤ (M_φ * R) / (‖z‖ ^ 2 / 2) :=
            div_le_div₀ (by positivity) hnum_le (by positivity) hden_ge
        _ = 2 * M_φ * R / ‖z‖ ^ 2 := by ring
    calc 1 / (2 * Real.pi) * ‖∫ t in E, φC t * (t : ℂ) / (z * ((t : ℂ) - z))‖
        ≤ 1 / (2 * Real.pi) * ((2 * M_φ * R / ‖z‖ ^ 2) * volume.real E) :=
          mul_le_mul_of_nonneg_left hbound_int (by positivity)
      _ = 2 * M_φ * R * volume.real E / (2 * Real.pi) / ‖z‖ ^ 2 := by ring
  · -- MemLp H_plus 2 volume
    exact (hmem.const_mul _).add ((Lp.memLp _).const_mul _)
  · -- MemLp H_minus 2 volume
    exact (hmem.const_mul _).add ((Lp.memLp _).const_mul _)

/-! ### Section 2: Hahn–Banach Skew-Symmetric Dual Extraction -/

private lemma exists_skew_dual_carleson_rep {N : ℕ} {E : Set ℝ} (hE : IsCompact E)
    (hE_pos : 0 < volume E) {ε₁ C_Carl C_emb : ℝ} (hCCarl : 0 < C_Carl) (hCemb : 0 < C_emb)
    (hEmb : ∀ (μ : Measure ℂ), IsFiniteMeasure μ → IsCarlesonMeasureUHP μ C_Carl →
      (∀ᵐ w ∂μ, 0 < w.im ∧ ε₁ ≤ harmonicMeasureUHP E w) →
      ∀ (H : ℂ → ℂ) (H_plus H_minus : ℝ → ℂ),
        IsBoundedHolomorphicOn (Complex.ofReal '' E)ᶜ H →
        HasL2BoundaryValues E H H_plus H_minus →
        ∫ w, ‖H w‖ ∂μ ≤
          C_emb * C_Carl * ((∫ x in E, ‖H_plus x‖) + ∫ x in E, ‖H_minus x‖))
    {b : Fin N → Fin N → ℂ → ℂ} (hb_skew : ∀ j k z, b k j z = -b j k z)
    (hb_data : ∀ j k,
      IntegrableOn (fun z : ℂ ↦ ‖b j k z‖) {z : ℂ | 0 < z.im} volume ∧
      AEStronglyMeasurable (b j k) volume ∧
      IsFiniteMeasure
        ((volume.restrict {z : ℂ | 0 < z.im}).withDensity (fun z ↦ ENNReal.ofReal ‖b j k z‖)) ∧
      IsCarlesonMeasureUHP
        ((volume.restrict {z : ℂ | 0 < z.im}).withDensity (fun z ↦ ENNReal.ofReal ‖b j k z‖))
        C_Carl ∧
      ∀ᵐ w ∂((volume.restrict {z : ℂ | 0 < z.im}).withDensity (fun z ↦ ENNReal.ofReal ‖b j k z‖)),
        0 < w.im ∧ ε₁ ≤ harmonicMeasureUHP E w) :
    let M_a : ℝ := 8 * C_emb * C_Carl
    ∃ (α_plus α_minus : Fin N → Fin N → ℝ → ℂ),
      (∀ j k, StronglyMeasurable (α_plus j k) ∧ StronglyMeasurable (α_minus j k)) ∧
      (∀ j k x, ‖α_plus j k x‖ ≤ M_a ∧ ‖α_minus j k x‖ ≤ M_a) ∧
      (∀ j k x, α_plus k j x = -α_plus j k x ∧ α_minus k j x = -α_minus j k x) ∧
      ∀ (j k : Fin N) (H : ℂ → ℂ) (H_plus H_minus : ℝ → ℂ),
        IsBoundedHolomorphicOn (Complex.ofReal '' E)ᶜ H →
        HasL2BoundaryValues E H H_plus H_minus →
        ∫ x in E, (α_plus j k x * H_plus x - α_minus j k x * H_minus x) =
          (2 * Complex.I) * (∫ z in {z : ℂ | 0 < z.im}, b j k z * H z) +
          (2 * Complex.I) *
            (∫ z in {z : ℂ | 0 < z.im}, starRingEnd ℂ (b j k z) * H (starRingEnd ℂ z)) := by
  intro M_a
  have hMa_nn : 0 ≤ M_a := by dsimp only [M_a]; positivity
  set Ω : Set ℂ := (Complex.ofReal '' E)ᶜ
  set UHP : Set ℂ := {z : ℂ | 0 < z.im}
  have hUHP_open : IsOpen UHP := isOpen_lt continuous_const Complex.continuous_im
  have hUHP_sub : UHP ⊆ Ω := fun z hz ⟨t, _, htz⟩ ↦ by
    have hz_im : 0 < z.im := hz
    have : z.im = 0 := by rw [← htz]; simp
    linarith
  have hUHP_conj_sub : ∀ z ∈ UHP, starRingEnd ℂ z ∈ Ω := fun z hz ↦
    mem_compl_ofReal_conj_iff.mpr (hUHP_sub hz)
  -- Subspace V ⊆ L¹(E) × L¹(E) of boundary pairs of H∞(Ω) functions
  let V : Submodule ℂ (Lp ℂ 1 (volume.restrict E) × Lp ℂ 1 (volume.restrict E)) :=
    { carrier := {p | ∃ (H : ℂ → ℂ) (Hp Hm : ℝ → ℂ),
        IsBoundedHolomorphicOn Ω H ∧ HasL2BoundaryValues E H Hp Hm ∧
        (p.1 : ℝ → ℂ) =ᵐ[volume.restrict E] Hp ∧ (p.2 : ℝ → ℂ) =ᵐ[volume.restrict E] Hm}
      zero_mem' := ⟨0, 0, 0,
        ⟨differentiableOn_const 0, 0, le_rfl, fun _ _ ↦ by simp⟩,
        hasL2BoundaryValues_const E 0,
        Lp.coeFn_zero ℂ 1 (volume.restrict E), Lp.coeFn_zero ℂ 1 (volume.restrict E)⟩
      add_mem' := fun {p₁ p₂} ⟨H₁, Hp₁, Hm₁, hH₁, hbv₁, hp₁, hm₁⟩
          ⟨H₂, Hp₂, Hm₂, hH₂, hbv₂, hp₂, hm₂⟩ ↦ by
        obtain ⟨M₁, hM₁, hB₁⟩ := hH₁.exists_norm_le
        obtain ⟨M₂, hM₂, hB₂⟩ := hH₂.exists_norm_le
        refine ⟨fun z ↦ H₁ z + H₂ z, fun x ↦ Hp₁ x + Hp₂ x, fun x ↦ Hm₁ x + Hm₂ x,
          ⟨hH₁.differentiableOn.add hH₂.differentiableOn, M₁ + M₂, add_nonneg hM₁ hM₂,
            fun z hz ↦ (norm_add_le _ _).trans (add_le_add (hB₁ z hz) (hB₂ z hz))⟩,
          hasL2BoundaryValues_add hE hbv₁ hbv₂, ?_, ?_⟩
        · filter_upwards [Lp.coeFn_add p₁.1 p₂.1, hp₁, hp₂] with x h1 h2 h3
          rw [Prod.fst_add, h1, Pi.add_apply, h2, h3]
        · filter_upwards [Lp.coeFn_add p₁.2 p₂.2, hm₁, hm₂] with x h1 h2 h3
          rw [Prod.snd_add, h1, Pi.add_apply, h2, h3]
      smul_mem' := fun c {p} ⟨H, Hp, Hm, hH, hbv, hp, hm⟩ ↦ by
        obtain ⟨M, hM, hB⟩ := hH.exists_norm_le
        refine ⟨fun z ↦ c * H z, fun x ↦ c * Hp x, fun x ↦ c * Hm x,
          ⟨hH.differentiableOn.const_mul c, ‖c‖ * M, mul_nonneg (norm_nonneg _) hM,
            fun z hz ↦ by
              rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hB z hz) (norm_nonneg _)⟩,
          hasL2BoundaryValues_smul c hbv, ?_, ?_⟩
        · filter_upwards [Lp.coeFn_smul c p.1, hp] with x h1 h2
          rw [Prod.smul_fst, h1, Pi.smul_apply, smul_eq_mul, h2]
        · filter_upwards [Lp.coeFn_smul c p.2, hm] with x h1 h2
          rw [Prod.smul_snd, h1, Pi.smul_apply, smul_eq_mul, h2] }
  -- Uniqueness of H on Ω from boundary pair in V
  have hH_uniq : ∀ {H₁ H₂ : ℂ → ℂ} {Hp₁ Hm₁ Hp₂ Hm₂ : ℝ → ℂ},
      IsBoundedHolomorphicOn Ω H₁ → IsBoundedHolomorphicOn Ω H₂ →
      HasL2BoundaryValues E H₁ Hp₁ Hm₁ → HasL2BoundaryValues E H₂ Hp₂ Hm₂ →
      Hp₁ =ᵐ[volume.restrict E] Hp₂ → Hm₁ =ᵐ[volume.restrict E] Hm₂ →
      ∀ z ∈ Ω, H₁ z = H₂ z := fun {H₁ H₂ Hp₁ Hm₁ Hp₂ Hm₂} hH₁ hH₂ hbv₁ hbv₂ hp hm z hz ↦ by
    obtain ⟨M₁, hM₁, hB₁⟩ := hH₁.exists_norm_le
    obtain ⟨M₂, hM₂, hB₂⟩ := hH₂.exists_norm_le
    have hsub_hol : IsBoundedHolomorphicOn Ω (fun w ↦ H₁ w - H₂ w) :=
      ⟨hH₁.differentiableOn.sub hH₂.differentiableOn, M₁ + M₂, add_nonneg hM₁ hM₂,
        fun w hw ↦ (norm_sub_le _ _).trans (add_le_add (hB₁ w hw) (hB₂ w hw))⟩
    have hsub_bv := hasL2BoundaryValues_sub hE hbv₁ hbv₂
    have hbd0 : ∀ᵐ x ∂(volume.restrict E), ‖Hp₁ x - Hp₂ x‖ ≤ 0 ∧ ‖Hm₁ x - Hm₂ x‖ ≤ 0 := by
      filter_upwards [hp, hm] with x hpx hmx
      simp [hpx, hmx]
    have hle := norm_le_of_ae_boundary_le hE hE_pos le_rfl hsub_hol hsub_bv hbd0 z hz
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hle)
  -- Integrability and functional definition on H∞(Ω)
  let Λ_fun : Fin N → Fin N → (ℂ → ℂ) → ℂ := fun j k H ↦
    (2 * Complex.I) * (∫ z in UHP, b j k z * H z) +
    (2 * Complex.I) * (∫ z in UHP, starRingEnd ℂ (b j k z) * H (starRingEnd ℂ z))
  have hint_terms : ∀ (j k : Fin N) {H : ℂ → ℂ}, IsBoundedHolomorphicOn Ω H →
      IntegrableOn (fun z ↦ b j k z * H z) UHP volume ∧
      IntegrableOn (fun z ↦ starRingEnd ℂ (b j k z) * H (starRingEnd ℂ z)) UHP volume :=
    fun j k {H} hH ↦ by
      obtain ⟨M_H, hMH, hHB⟩ := hH.exists_norm_le
      have hb_int := (hb_data j k).1
      have hb_aem := (hb_data j k).2.1
      have hH_aem : AEStronglyMeasurable H (volume.restrict UHP) :=
        (hH.differentiableOn.continuousOn.mono hUHP_sub).aestronglyMeasurable
          hUHP_open.measurableSet
      have hHc_aem : AEStronglyMeasurable (fun z ↦ H (starRingEnd ℂ z)) (volume.restrict UHP) :=
        ((hH.differentiableOn.continuousOn.comp Complex.continuous_conj.continuousOn
          fun z hz ↦ hUHP_conj_sub z hz)).aestronglyMeasurable hUHP_open.measurableSet
      refine ⟨(hb_int.const_mul M_H).mono' (hb_aem.restrict.mul hH_aem) ?_,
        (hb_int.const_mul M_H).mono'
          ((Complex.continuous_conj.comp_aestronglyMeasurable hb_aem.restrict).mul hHc_aem) ?_⟩
      · refine (ae_restrict_iff' hUHP_open.measurableSet).mpr (.of_forall fun z hz ↦ ?_)
        rw [norm_mul, mul_comm M_H]
        exact mul_le_mul_of_nonneg_left (hHB z (hUHP_sub hz)) (norm_nonneg _)
      · refine (ae_restrict_iff' hUHP_open.measurableSet).mpr (.of_forall fun z hz ↦ ?_)
        rw [norm_mul, RCLike.norm_conj, mul_comm M_H]
        exact mul_le_mul_of_nonneg_left (hHB _ (hUHP_conj_sub z hz)) (norm_nonneg _)
  have hΛ_congr : ∀ (j k : Fin N) {H₁ H₂ : ℂ → ℂ},
      (∀ z ∈ Ω, H₁ z = H₂ z) → Λ_fun j k H₁ = Λ_fun j k H₂ := fun j k {H₁ H₂} heq ↦ by
    dsimp only [Λ_fun]
    congr 2
    · exact setIntegral_congr_fun hUHP_open.measurableSet fun z hz ↦ by rw [heq z (hUHP_sub hz)]
    · exact setIntegral_congr_fun hUHP_open.measurableSet fun z hz ↦ by
        rw [heq _ (hUHP_conj_sub z hz)]
  have hΛ_bound : ∀ (j k : Fin N) {H : ℂ → ℂ} {Hp Hm : ℝ → ℂ},
      IsBoundedHolomorphicOn Ω H → HasL2BoundaryValues E H Hp Hm →
      ‖Λ_fun j k H‖ ≤ 4 * C_emb * C_Carl * ((∫ x in E, ‖Hp x‖) + ∫ x in E, ‖Hm x‖) :=
    fun j k {H Hp Hm} hH hbv ↦ by
      rcases hb_data j k with ⟨_, hb_aem, hμ_fin, hμ_carl, hμ_supp⟩
      set μ := (volume.restrict UHP).withDensity (fun z ↦ ENNReal.ofReal ‖b j k z‖)
      have hf_meas : AEMeasurable (fun z : ℂ ↦ ENNReal.ofReal ‖b j k z‖) (volume.restrict UHP) :=
        hb_aem.restrict.norm.aemeasurable.ennreal_ofReal
      have hf_top : ∀ᵐ z ∂(volume.restrict UHP), ENNReal.ofReal ‖b j k z‖ < ⊤ :=
        .of_forall fun _ ↦ ENNReal.ofReal_lt_top
      have h1 : ‖∫ z in UHP, b j k z * H z‖ ≤
          C_emb * C_Carl * ((∫ x in E, ‖Hp x‖) + ∫ x in E, ‖Hm x‖) := by
        calc ‖∫ z in UHP, b j k z * H z‖
            ≤ ∫ z in UHP, ‖b j k z * H z‖ := norm_integral_le_integral_norm _
          _ = ∫ z in UHP, (ENNReal.ofReal ‖b j k z‖).toReal • ‖H z‖ := by
              refine integral_congr_ae (.of_forall fun z ↦ ?_)
              dsimp only
              rw [norm_mul, ENNReal.toReal_ofReal (norm_nonneg _), smul_eq_mul]
          _ = ∫ z, ‖H z‖ ∂μ :=
              (integral_withDensity_eq_integral_toReal_smul₀ hf_meas hf_top _).symm
          _ ≤ C_emb * C_Carl * ((∫ x in E, ‖Hp x‖) + ∫ x in E, ‖Hm x‖) :=
              hEmb μ hμ_fin hμ_carl hμ_supp H Hp Hm hH hbv
      have h2 : ‖∫ z in UHP, starRingEnd ℂ (b j k z) * H (starRingEnd ℂ z)‖ ≤
          C_emb * C_Carl * ((∫ x in E, ‖Hp x‖) + ∫ x in E, ‖Hm x‖) := by
        let Hs : ℂ → ℂ := fun z ↦ starRingEnd ℂ (H (starRingEnd ℂ z))
        have hHs_hol := isBoundedHolomorphicOn_conjReflect hH
        have hHs_bv := hasL2BoundaryValues_conjReflect hE hH hbv
        calc ‖∫ z in UHP, starRingEnd ℂ (b j k z) * H (starRingEnd ℂ z)‖
            ≤ ∫ z in UHP, ‖starRingEnd ℂ (b j k z) * H (starRingEnd ℂ z)‖ :=
              norm_integral_le_integral_norm _
          _ = ∫ z in UHP, (ENNReal.ofReal ‖b j k z‖).toReal • ‖Hs z‖ := by
              refine integral_congr_ae (.of_forall fun z ↦ ?_)
              dsimp only [Hs]
              rw [norm_mul, RCLike.norm_conj, RCLike.norm_conj,
                ENNReal.toReal_ofReal (norm_nonneg _), smul_eq_mul]
          _ = ∫ z, ‖Hs z‖ ∂μ :=
              (integral_withDensity_eq_integral_toReal_smul₀ hf_meas hf_top _).symm
          _ ≤ C_emb * C_Carl *
                ((∫ x in E, ‖starRingEnd ℂ (Hm x)‖) + ∫ x in E, ‖starRingEnd ℂ (Hp x)‖) :=
              hEmb μ hμ_fin hμ_carl hμ_supp Hs _ _ hHs_hol hHs_bv
          _ = C_emb * C_Carl * ((∫ x in E, ‖Hp x‖) + ∫ x in E, ‖Hm x‖) := by
              simp_rw [RCLike.norm_conj]; rw [add_comm]
      dsimp only [Λ_fun]
      calc ‖(2 * Complex.I) * (∫ z in UHP, b j k z * H z) +
              (2 * Complex.I) * (∫ z in UHP, starRingEnd ℂ (b j k z) * H (starRingEnd ℂ z))‖
          ≤ ‖(2 * Complex.I) * (∫ z in UHP, b j k z * H z)‖ +
              ‖(2 * Complex.I) * (∫ z in UHP, starRingEnd ℂ (b j k z) * H (starRingEnd ℂ z))‖ :=
            norm_add_le _ _
        _ = 2 * ‖∫ z in UHP, b j k z * H z‖ +
              2 * ‖∫ z in UHP, starRingEnd ℂ (b j k z) * H (starRingEnd ℂ z)‖ := by
            simp only [norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one]
        _ ≤ 4 * C_emb * C_Carl * ((∫ x in E, ‖Hp x‖) + ∫ x in E, ‖Hm x‖) := by linarith
  -- Extract bounded measurable (a_plus j k, a_minus j k) for each (j, k) via Hahn–Banach
  have hex_pair : ∀ j k : Fin N, ∃ a_p a_m : ℝ → ℂ,
      StronglyMeasurable a_p ∧ StronglyMeasurable a_m ∧
      (∀ x, ‖a_p x‖ ≤ M_a) ∧ (∀ x, ‖a_m x‖ ≤ M_a) ∧
      ∀ (H : ℂ → ℂ) (Hp Hm : ℝ → ℂ),
        IsBoundedHolomorphicOn Ω H → HasL2BoundaryValues E H Hp Hm →
        ∫ x in E, (a_p x * Hp x - a_m x * Hm x) = Λ_fun j k H := fun j k ↦ by
    let Λ_lin : V →ₗ[ℂ] ℂ :=
      { toFun := fun p ↦ Λ_fun j k (Classical.choose p.2)
        map_add' := fun p₁ p₂ ↦ by
          obtain ⟨Hp₁, Hm₁, hH₁, hbv₁, hp₁, hm₁⟩ := Classical.choose_spec p₁.2
          obtain ⟨Hp₂, Hm₂, hH₂, hbv₂, hp₂, hm₂⟩ := Classical.choose_spec p₂.2
          obtain ⟨Hp₃, Hm₃, hH₃, hbv₃, hp₃, hm₃⟩ := Classical.choose_spec (p₁ + p₂).2
          have hadd_p : (fun x ↦ Hp₁ x + Hp₂ x) =ᵐ[volume.restrict E] Hp₃ := by
            filter_upwards [Lp.coeFn_add p₁.1.1 p₂.1.1, hp₁, hp₂, hp₃] with x ha h1 h2 h3
            rw [← h1, ← h2, ← Pi.add_apply, ← ha]
            exact h3
          have hadd_m : (fun x ↦ Hm₁ x + Hm₂ x) =ᵐ[volume.restrict E] Hm₃ := by
            filter_upwards [Lp.coeFn_add p₁.1.2 p₂.1.2, hm₁, hm₂, hm₃] with x ha h1 h2 h3
            rw [← h1, ← h2, ← Pi.add_apply, ← ha]
            exact h3
          obtain ⟨M₁, hM₁, hB₁⟩ := hH₁.exists_norm_le
          obtain ⟨M₂, hM₂, hB₂⟩ := hH₂.exists_norm_le
          have hadd_hol : IsBoundedHolomorphicOn Ω
              (fun z ↦ Classical.choose p₁.2 z + Classical.choose p₂.2 z) :=
            ⟨hH₁.differentiableOn.add hH₂.differentiableOn, M₁ + M₂, add_nonneg hM₁ hM₂,
              fun z hz ↦ (norm_add_le _ _).trans (add_le_add (hB₁ z hz) (hB₂ z hz))⟩
          have heq := hH_uniq hH₃ hadd_hol hbv₃ (hasL2BoundaryValues_add hE hbv₁ hbv₂)
            hadd_p.symm hadd_m.symm
          rw [hΛ_congr j k heq]
          dsimp only [Λ_fun]
          have h1 := hint_terms j k hH₁
          have h2 := hint_terms j k hH₂
          simp_rw [mul_add]
          rw [integral_add h1.1 h2.1, integral_add h1.2 h2.2]; ring
        map_smul' := fun c p ↦ by
          obtain ⟨Hp₁, Hm₁, hH₁, hbv₁, hp₁, hm₁⟩ := Classical.choose_spec p.2
          obtain ⟨Hp₂, Hm₂, hH₂, hbv₂, hp₂, hm₂⟩ := Classical.choose_spec (c • p).2
          have hsm_p : (fun x ↦ c * Hp₁ x) =ᵐ[volume.restrict E] Hp₂ := by
            filter_upwards [Lp.coeFn_smul c p.1.1, hp₁, hp₂] with x hs h1 h2
            rw [← h1, ← smul_eq_mul, ← Pi.smul_apply, ← hs]
            exact h2
          have hsm_m : (fun x ↦ c * Hm₁ x) =ᵐ[volume.restrict E] Hm₂ := by
            filter_upwards [Lp.coeFn_smul c p.1.2, hm₁, hm₂] with x hs h1 h2
            rw [← h1, ← smul_eq_mul, ← Pi.smul_apply, ← hs]
            exact h2
          obtain ⟨M₁, hM₁, hB₁⟩ := hH₁.exists_norm_le
          have hsm_hol : IsBoundedHolomorphicOn Ω (fun z ↦ c * Classical.choose p.2 z) :=
            ⟨hH₁.differentiableOn.const_mul c, ‖c‖ * M₁, mul_nonneg (norm_nonneg _) hM₁,
              fun z hz ↦ by
                rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hB₁ z hz) (norm_nonneg _)⟩
          have heq := hH_uniq hH₂ hsm_hol hbv₂ (hasL2BoundaryValues_smul c hbv₁)
            hsm_p.symm hsm_m.symm
          rw [hΛ_congr j k heq]
          dsimp only [Λ_fun, RingHom.id_apply, smul_eq_mul]
          have hmul1 : ∀ z, b j k z * (c * Classical.choose p.2 z) =
              c * (b j k z * Classical.choose p.2 z) := fun _ ↦ by ring
          have hmul2 : ∀ z, starRingEnd ℂ (b j k z) * (c * Classical.choose p.2 (starRingEnd ℂ z)) =
              c * (starRingEnd ℂ (b j k z) * Classical.choose p.2 (starRingEnd ℂ z)) :=
            fun _ ↦ by ring
          simp_rw [hmul1, hmul2, integral_const_mul]; ring }
    have hΛ_bd : ∀ p : V, ‖Λ_lin p‖ ≤ M_a * ‖p‖ := fun p ↦ by
      obtain ⟨Hp, Hm, hH, hbv, hp, hm⟩ := Classical.choose_spec p.2
      have h1 := hΛ_bound j k hH hbv
      rw [norm_Lp_one_eq_integral_norm hp, norm_Lp_one_eq_integral_norm hm] at h1
      have hsum_le : ‖p.1.1‖ + ‖p.1.2‖ ≤ 2 * ‖p‖ := by
        have hp_norm : ‖p‖ = max ‖p.1.1‖ ‖p.1.2‖ := Prod.norm_def p.1
        linarith [le_max_left ‖p.1.1‖ ‖p.1.2‖, le_max_right ‖p.1.1‖ ‖p.1.2‖]
      calc ‖Λ_lin p‖ ≤ 4 * C_emb * C_Carl * (‖p.1.1‖ + ‖p.1.2‖) := h1
        _ ≤ 4 * C_emb * C_Carl * (2 * ‖p‖) :=
            mul_le_mul_of_nonneg_left hsum_le (by positivity)
        _ = M_a * ‖p‖ := by dsimp only [M_a]; ring
    let Λ : StrongDual ℂ V := Λ_lin.mkContinuous M_a hΛ_bd
    have hΛ_norm : ‖Λ‖ ≤ M_a := ContinuousLinearMap.opNorm_le_bound _ hMa_nn hΛ_bd
    obtain ⟨Φ, hΦ_ext, hΦ_norm⟩ := exists_extension_norm_eq V Λ
    obtain ⟨a_p, a_m, hap_sm, ham_sm, hap_le, ham_le, hrep⟩ :=
      exists_bdd_rep_of_strongDual_L1_prod hE hMa_nn Φ (hΦ_norm.trans_le hΛ_norm)
    refine ⟨a_p, a_m, hap_sm, ham_sm, hap_le, ham_le, fun H Hp Hm hH hbv ↦ ?_⟩
    obtain ⟨hp2, hm2, hp1, hm1⟩ := hasL2BoundaryValues_memLp_restrict hE hH hbv
    let p : V := ⟨(hp1.toLp Hp, hm1.toLp Hm), ⟨H, Hp, Hm, hH, hbv, hp1.coeFn_toLp, hm1.coeFn_toLp⟩⟩
    rw [← hrep Hp Hm hp2 hm2 hp1 hm1]
    have hext : Φ p.1 = Λ p := hΦ_ext p
    rw [hext]
    change Λ_fun j k (Classical.choose p.2) = Λ_fun j k H
    obtain ⟨Hp', Hm', hH', hbv', hp', hm'⟩ := Classical.choose_spec p.2
    exact hΛ_congr j k (hH_uniq hH' hH hbv' hbv
      (hp'.symm.trans hp1.coeFn_toLp) (hm'.symm.trans hm1.coeFn_toLp))
  choose a_p a_m hap_sm ham_sm hap_le ham_le ha_rep using hex_pair
  let α_plus : Fin N → Fin N → ℝ → ℂ := fun j k x ↦ (1 / 2 : ℂ) * (a_p j k x - a_p k j x)
  let α_minus : Fin N → Fin N → ℝ → ℂ := fun j k x ↦ (1 / 2 : ℂ) * (a_m j k x - a_m k j x)
  refine ⟨α_plus, α_minus,
    fun j k ↦ ⟨((hap_sm j k).sub (hap_sm k j)).const_mul _,
      ((ham_sm j k).sub (ham_sm k j)).const_mul _⟩,
    fun j k x ↦ ⟨?_, ?_⟩,
    fun j k x ↦ ⟨by dsimp only [α_plus]; ring, by dsimp only [α_minus]; ring⟩,
    fun j k H Hp Hm hH hbv ↦ ?_⟩
  · dsimp only [α_plus]
    rw [norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
    linarith [(norm_sub_le (a_p j k x) (a_p k j x)).trans
      (add_le_add (hap_le j k x) (hap_le k j x))]
  · dsimp only [α_minus]
    rw [norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
    linarith [(norm_sub_le (a_m j k x) (a_m k j x)).trans
      (add_le_add (ham_le j k x) (ham_le k j x))]
  · obtain ⟨_, _, hp1, hm1⟩ := hasL2BoundaryValues_memLp_restrict hE hH hbv
    have hint : ∀ i l, IntegrableOn (fun x ↦ a_p i l x * Hp x - a_m i l x * Hm x) E volume :=
      fun i l ↦ by
        have h1 : Integrable (fun x ↦ a_p i l x * Hp x) (volume.restrict E) :=
          (memLp_one_iff_integrable.mp hp1).norm.const_mul M_a |>.mono'
            ((hap_sm i l).aestronglyMeasurable.mul hp1.aestronglyMeasurable)
            (.of_forall fun x ↦ by
              rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hap_le i l x) (norm_nonneg _))
        have h2 : Integrable (fun x ↦ a_m i l x * Hm x) (volume.restrict E) :=
          (memLp_one_iff_integrable.mp hm1).norm.const_mul M_a |>.mono'
            ((ham_sm i l).aestronglyMeasurable.mul hm1.aestronglyMeasurable)
            (.of_forall fun x ↦ by
              rw [norm_mul]; exact mul_le_mul_of_nonneg_right (ham_le i l x) (norm_nonneg _))
        exact h1.sub h2
    have hpt : ∀ x, α_plus j k x * Hp x - α_minus j k x * Hm x =
        (1 / 2 : ℂ) * ((a_p j k x * Hp x - a_m j k x * Hm x) -
          (a_p k j x * Hp x - a_m k j x * Hm x)) := fun x ↦ by
      dsimp only [α_plus, α_minus]; ring
    simp_rw [hpt]
    rw [integral_const_mul, integral_sub (hint j k) (hint k j), ha_rep j k H Hp Hm hH hbv,
      ha_rep k j H Hp Hm hH hbv]
    have hΛ_skew : Λ_fun k j H = -Λ_fun j k H := by
      dsimp only [Λ_fun]
      simp_rw [hb_skew j k, map_neg, neg_mul, integral_neg]
      ring
    rw [hΛ_skew]; ring

/-! ### Section 3: Regular-Compact Real-Symmetric Corona Theorem -/

private lemma denjoy_corona_regular_realSymmetric
    (hCarlEmb : ∀ {ε₁ : ℝ}, 0 < ε₁ → ε₁ < 1 →
      ∃ C : ℝ, 0 < C ∧
        ∀ (E : Set ℝ), IsCompact E → 0 < volume E →
          ∀ (μ : Measure ℂ) (M : ℝ), IsFiniteMeasure μ → IsCarlesonMeasureUHP μ M →
            (∀ᵐ w ∂μ, 0 < w.im ∧ ε₁ ≤ harmonicMeasureUHP E w) →
            ∀ (H : ℂ → ℂ) (H_plus H_minus : ℝ → ℂ),
              IsBoundedHolomorphicOn (Complex.ofReal '' E)ᶜ H →
              HasL2BoundaryValues E H H_plus H_minus →
              ∫ w, ‖H w‖ ∂μ ≤
                C * M * ((∫ x in E, ‖H_plus x‖) + ∫ x in E, ‖H_minus x‖))
    {N : ℕ} (hN : 0 < N) {δ : ℝ} (hδ : 0 < δ) :
    ∃ M₀ : ℝ, 0 ≤ M₀ ∧
      ∀ (E : Set ℝ), IsCompact E → 0 < volume E → volume (frontier E) = 0 →
        ∀ (F : Fin N → ℂ → ℂ),
          IsCoronaTupleOn (Complex.ofReal '' E)ᶜ δ F →
          (∀ j, IsRealSymmetricOn (Complex.ofReal '' E)ᶜ (F j)) →
          HasCoronaBezoutSolutionOn (Complex.ofReal '' E)ᶜ M₀ F := by
  obtain ⟨ε₁, C_disk, C_Carl, hε₁_pos, hε₁_lt, hCdisk_pos, hCCarl_pos, hglue⟩ :=
    denjoy_glued_koszul_green hN hδ
  obtain ⟨C_emb, hCemb_pos, hEmb⟩ := hCarlEmb hε₁_pos (by linarith)
  set M_a : ℝ := 8 * C_emb * C_Carl
  set M₀ : ℝ := C_disk + (N : ℝ) * M_a
  have hMa_nn : 0 ≤ M_a := by dsimp only [M_a]; positivity
  have hM₀_nn : 0 ≤ M₀ := by dsimp only [M₀]; positivity
  refine ⟨M₀, hM₀_nn, fun E hE hE_pos hfr F hF hF_sym ↦ ?_⟩
  set Ω : Set ℂ := (Complex.ofReal '' E)ᶜ
  set UHP : Set ℂ := {z : ℂ | 0 < z.im}
  have hF_hol : ∀ j, IsBoundedHolomorphicOn Ω (F j) := hF.2.2.1
  have hF_le : ∀ j, ∀ z ∈ Ω, ‖F j z‖ ≤ 1 := hF.2.2.2.1
  obtain ⟨g_b, b, hgb_sm, hgb_le, hgb_bez, hb_skew, hb_data, hgreen⟩ :=
    hglue E hE hfr F hF hF_sym
  obtain ⟨α_plus, α_minus, hα_sm, hα_le, hα_skew, hα_rep⟩ :=
    exists_skew_dual_carleson_rep hE hE_pos hCCarl_pos hCemb_pos
      (fun μ hfin hcarl hsupp H Hp Hm hH hbv ↦
        hEmb E hE hE_pos μ C_Carl hfin hcarl hsupp H Hp Hm hH hbv)
      hb_skew hb_data
  -- Extract boundary values F_plus, F_minus for each F j
  have hF_bv_ex : ∀ j, ∃ (Fp Fm : ℝ → ℂ),
      StronglyMeasurable Fp ∧ StronglyMeasurable Fm ∧
      HasL2BoundaryValues E (F j) Fp Fm ∧ ∀ x, ‖Fp x‖ ≤ 1 ∧ ‖Fm x‖ ≤ 1 := fun j ↦
    exists_Hinfty_boundary_values hE zero_le_one (hF_hol j) (hF_le j)
  choose F_plus F_minus hFp_sm hFm_sm hF_bv hF_b_le using hF_bv_ex
  -- F_minus j = conj (F_plus j) a.e. by real symmetry
  have hFm_conj : ∀ j, F_minus j =ᵐ[volume] fun x ↦ starRingEnd ℂ (F_plus j x) := fun j ↦ by
    have hrefl := hasL2BoundaryValues_conjReflect hE (hF_hol j) (hF_bv j)
    have heq : ∀ z ∈ Ω, starRingEnd ℂ (F j (starRingEnd ℂ z)) = F j z := fun z hz ↦ by
      have h1 := (isRealSymmetricOn_def.mp (hF_sym j)) z hz
      simpa using congrArg (starRingEnd ℂ) h1
    exact (hasL2BoundaryValues_unique hE (hF_bv j) (hasL2BoundaryValues_congr_hol heq hrefl)).2
  -- Boundary Bézout identity for F_plus * g_b and F_minus * conj(g_b)
  have hbez_plus : ∀ᵐ x ∂volume, ∑ j : Fin N, F_plus j x * g_b j x = 1 := by
    refine hgb_bez F_plus ?_ ?_
    · intro j A _
      have hfinA : IsFiniteMeasure (volume.restrict (Set.Icc (-A) A)) :=
        ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; exact ENNReal.ofReal_lt_top⟩
      exact MemLp.of_bound (hFp_sm j).aestronglyMeasurable.restrict 1
        (.of_forall fun x ↦ (hF_b_le j x).1)
    · intro j A _
      have hlim := tendsto_L2_upper_of_hasL2BoundaryValues hE (hF_bv j)
      obtain ⟨c, φ, hmem, hrep, hp_ae, _⟩ := (hasL2BoundaryValues_def ..).1 (hF_bv j)
      refine squeeze_zero' (.of_forall fun y ↦ setIntegral_nonneg measurableSet_Icc
        fun _ _ ↦ sq_nonneg _) ?_ hlim
      filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
      have hdiff_mem : MemLp (fun x : ℝ ↦ F j ((x : ℂ) + (y : ℂ) * Complex.I) - F_plus j x)
          2 volume := by
        have h1 : MemLp (fun x : ℝ ↦ cauchyE E φ ((x : ℂ) + (y : ℂ) * Complex.I)) 2 volume :=
          cauchyE_upper_memLp hE.measurableSet hmem hy
        have h2 : MemLp (fun x : ℝ ↦
            (1 / 2 : ℂ) * E.indicator φ x +
              (Complex.I / 2) * hilbertTransform1D (hmem.toLp _) x) 2 volume :=
          (hmem.const_mul _).add ((Lp.memLp _).const_mul _)
        refine (h1.sub h2).ae_eq ?_
        filter_upwards [hp_ae] with x hpx
        have hmem_z : (x : ℂ) + (y : ℂ) * Complex.I ∈ Ω := fun ⟨t, _, htz⟩ ↦ by
          have := congrArg Complex.im htz; simp at this; linarith
        dsimp only [Pi.sub_apply]
        rw [hrep _ hmem_z, hpx]; ring
      have hsq_int : Integrable (fun x : ℝ ↦
          ‖F j ((x : ℂ) + (y : ℂ) * Complex.I) - F_plus j x‖ ^ 2) volume := by
        simpa [ENNReal.toReal_ofNat] using
          hdiff_mem.integrable_norm_rpow (by norm_num) (by norm_num)
      exact setIntegral_le_integral hsq_int (.of_forall fun _ ↦ sq_nonneg _)
  have hbez_minus : ∀ᵐ x ∂volume, ∑ j : Fin N, F_minus j x * starRingEnd ℂ (g_b j x) = 1 := by
    have hall : ∀ᵐ x ∂volume, ∀ j : Fin N, F_minus j x = starRingEnd ℂ (F_plus j x) :=
      ae_all_iff.mpr hFm_conj
    filter_upwards [hbez_plus, hall] with x hbx hfx
    have h1 := congrArg (starRingEnd ℂ) hbx
    simp only [map_sum, map_mul, map_one] at h1
    simpa [hfx] using h1
  -- Define corrected boundary functions h_plus, h_minus
  let h_plus : Fin N → ℝ → ℂ := fun j x ↦ g_b j x - ∑ k : Fin N, F_plus k x * α_plus j k x
  let h_minus : Fin N → ℝ → ℂ :=
    fun j x ↦ starRingEnd ℂ (g_b j x) - ∑ k : Fin N, F_minus k x * α_minus j k x
  have hhp_sm : ∀ j, StronglyMeasurable (h_plus j) := fun j ↦
    (hgb_sm j).sub (Finset.stronglyMeasurable_fun_sum Finset.univ fun k _ ↦
      (hFp_sm k).mul (hα_sm j k).1)
  have hhm_sm : ∀ j, StronglyMeasurable (h_minus j) := fun j ↦
    (Complex.continuous_conj.comp_stronglyMeasurable (hgb_sm j)).sub
      (Finset.stronglyMeasurable_fun_sum Finset.univ fun k _ ↦ (hFm_sm k).mul (hα_sm j k).2)
  have hhp_le : ∀ j x, ‖h_plus j x‖ ≤ M₀ := fun j x ↦ by
    dsimp only [h_plus, M₀]
    refine (norm_sub_le _ _).trans (add_le_add (hgb_le j x) ?_)
    calc ‖∑ k : Fin N, F_plus k x * α_plus j k x‖
        ≤ ∑ k : Fin N, ‖F_plus k x * α_plus j k x‖ := norm_sum_le _ _
      _ ≤ ∑ _k : Fin N, M_a := Finset.sum_le_sum fun k _ ↦ by
            rw [norm_mul]
            exact (mul_le_mul (hF_b_le k x).1 (hα_le j k x).1 (norm_nonneg _) zero_le_one).trans
              (by rw [one_mul])
      _ = (N : ℝ) * M_a := by simp
  have hhm_le : ∀ j x, ‖h_minus j x‖ ≤ M₀ := fun j x ↦ by
    dsimp only [h_minus, M₀]
    refine (norm_sub_le _ _).trans (add_le_add (by rw [RCLike.norm_conj]; exact hgb_le j x) ?_)
    calc ‖∑ k : Fin N, F_minus k x * α_minus j k x‖
        ≤ ∑ k : Fin N, ‖F_minus k x * α_minus j k x‖ := norm_sum_le _ _
      _ ≤ ∑ _k : Fin N, M_a := Finset.sum_le_sum fun k _ ↦ by
            rw [norm_mul]
            exact (mul_le_mul (hF_b_le k x).2 (hα_le j k x).2 (norm_nonneg _) zero_le_one).trans
              (by rw [one_mul])
      _ = (N : ℝ) * M_a := by simp
  -- Skew-symmetry kills the correction in the Bézout sum
  have hskew_sum_zero : ∀ (v : Fin N → ℂ) (α : Fin N → Fin N → ℂ),
      (∀ j k, α k j = -α j k) → ∑ j : Fin N, ∑ k : Fin N, v j * v k * α j k = 0 :=
    fun v α hsk ↦ by
      set S : ℂ := ∑ j : Fin N, ∑ k : Fin N, v j * v k * α j k
      have hneg : S = -S := by
        dsimp only [S]
        conv_lhs => rw [Finset.sum_comm]
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [hsk k j]; ring
      have h2 : (2 : ℂ) * S = 0 := by linear_combination hneg
      exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  have hh_bez_plus : ∀ᵐ x ∂volume, ∑ j : Fin N, F_plus j x * h_plus j x = 1 := by
    filter_upwards [hbez_plus] with x hbx
    dsimp only [h_plus]
    simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    have hkill : ∑ j : Fin N, ∑ k : Fin N, F_plus j x * (F_plus k x * α_plus j k x) = 0 := by
      have heq : ∀ j k, F_plus j x * (F_plus k x * α_plus j k x) =
          F_plus j x * F_plus k x * α_plus j k x := fun _ _ ↦ by ring
      simp_rw [heq]
      exact hskew_sum_zero (fun j ↦ F_plus j x) (fun j k ↦ α_plus j k x)
        fun j k ↦ (hα_skew j k x).1
    rw [hbx, hkill, sub_zero]
  have hh_bez_minus : ∀ᵐ x ∂volume, ∑ j : Fin N, F_minus j x * h_minus j x = 1 := by
    filter_upwards [hbez_minus] with x hbx
    dsimp only [h_minus]
    simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    have hkill : ∑ j : Fin N, ∑ k : Fin N, F_minus j x * (F_minus k x * α_minus j k x) = 0 := by
      have heq : ∀ j k, F_minus j x * (F_minus k x * α_minus j k x) =
          F_minus j x * F_minus k x * α_minus j k x := fun _ _ ↦ by ring
      simp_rw [heq]
      exact hskew_sum_zero (fun j ↦ F_minus j x) (fun j k ↦ α_minus j k x)
        fun j k ↦ (hα_skew j k x).2
    rw [hbx, hkill, sub_zero]
  -- Construct holomorphic g j = c j + cauchyE E (ψ j) for each j
  have hfinE : IsFiniteMeasure (volume.restrict E) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hE.measure_lt_top⟩
  let ψ : Fin N → ℝ → ℂ := fun j x ↦ h_plus j x - h_minus j x
  let u : Fin N → ℝ → ℂ := fun j x ↦ (1 / 2 : ℂ) * (h_plus j x + h_minus j x)
  have hψ_sm : ∀ j, StronglyMeasurable (ψ j) := fun j ↦ (hhp_sm j).sub (hhm_sm j)
  have hψ_bd : ∀ j x, ‖ψ j x‖ ≤ 2 * M₀ := fun j x ↦ by
    dsimp only [ψ]
    linarith [(norm_sub_le _ _).trans (add_le_add (hhp_le j x) (hhm_le j x))]
  have hmem_ψ : ∀ j, MemLp (E.indicator (ψ j)) 2 (volume : Measure ℝ) := fun j ↦ by
    refine (memLp_indicator_iff_restrict hE.measurableSet.nullMeasurableSet).2 ?_
    exact MemLp.of_bound (hψ_sm j).aestronglyMeasurable.restrict (2 * M₀)
      (.of_forall fun x ↦ hψ_bd j x)
  have hex_const : ∀ j : Fin N, ∃ c : ℂ,
      ∀ᵐ x ∂(volume.restrict E),
        u j x - (Complex.I / 2) * hilbertTransform1D ((hmem_ψ j).toLp _) x = c := fun j ↦ by
    let w : ℝ → ℂ := fun x ↦ u j x - (Complex.I / 2) * hilbertTransform1D ((hmem_ψ j).toLp _) x
    have hw_int : IntegrableOn w E volume := by
      have hu_int : IntegrableOn (u j) E volume :=
        memLp_one_iff_integrable.mp (MemLp.of_bound
          (((hhp_sm j).add (hhm_sm j)).const_mul _).aestronglyMeasurable.restrict M₀
          (.of_forall fun x ↦ by
            dsimp only [u]
            rw [norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
            linarith [(norm_add_le _ _).trans (add_le_add (hhp_le j x) (hhm_le j x))]))
      have hR_int : IntegrableOn
          (fun x ↦ (Complex.I / 2) * hilbertTransform1D ((hmem_ψ j).toLp _) x) E volume :=
        memLp_one_iff_integrable.mp
          ((((Lp.memLp (hilbertTransform1D ((hmem_ψ j).toLp _))).restrict E).mono_exponent
            (by norm_num : (1 : ℝ≥0∞) ≤ 2)).const_mul _)
      exact hu_int.sub hR_int
    refine exists_const_of_integral_contDiff_zero hE hE_pos hfr hw_int ?_
    intro φ hφ_diff hφ_supp hφ_sub hφ_zero
    obtain ⟨hmem_φ, hH_hol, hH_dec, hH_bv, hHp_m2, hHm_m2, hH_Ec, hHp_L2, hHm_L2⟩ :=
      test_cauchyE_admissible hE hφ_diff hφ_supp hφ_sub hφ_zero
    set φC : ℝ → ℂ := fun t ↦ (φ t : ℂ)
    set H := cauchyE E φC
    set H_plus : ℝ → ℂ := fun x ↦
      (1 / 2 : ℂ) * E.indicator φC x + (Complex.I / 2) * hilbertTransform1D (hmem_φ.toLp _) x
    set H_minus : ℝ → ℂ := fun x ↦
      -(1 / 2 : ℂ) * E.indicator φC x + (Complex.I / 2) * hilbertTransform1D (hmem_φ.toLp _) x
    have hgreen_j := hgreen j H H_plus H_minus hH_hol hH_dec hHp_m2 hHm_m2 hH_Ec hHp_L2 hHm_L2
    -- Apply hα_rep to F k * H for each k
    have hα_FH : ∀ k : Fin N,
        ∫ x in E, (α_plus j k x * (F_plus k x * H_plus x) -
          α_minus j k x * (F_minus k x * H_minus x)) =
        (2 * Complex.I) * (∫ z in UHP, b j k z * (F k z * H z)) +
        (2 * Complex.I) *
          (∫ z in UHP, starRingEnd ℂ (b j k z) * (F k (starRingEnd ℂ z) * H (starRingEnd ℂ z))) :=
      fun k ↦ by
        obtain ⟨MF, hMF, hFB⟩ := (hF_hol k).exists_norm_le
        obtain ⟨MH, hMH, hHB⟩ := hH_hol.exists_norm_le
        have hFH_hol : IsBoundedHolomorphicOn Ω (fun z ↦ F k z * H z) :=
          ⟨(hF_hol k).differentiableOn.mul hH_hol.differentiableOn, MF * MH,
            mul_nonneg hMF hMH, fun z hz ↦ by
              rw [norm_mul]; exact mul_le_mul (hFB z hz) (hHB z hz) (norm_nonneg _) hMF⟩
        exact hα_rep j k (fun z ↦ F k z * H z) (fun x ↦ F_plus k x * H_plus x)
          (fun x ↦ F_minus k x * H_minus x) hFH_hol
          (hasL2BoundaryValues_mul hE (hF_hol k) hH_hol (hF_bv k) hH_bv)
    have hHp1 : IntegrableOn H_plus E volume :=
      memLp_one_iff_integrable.mp ((hHp_m2.restrict E).mono_exponent (by norm_num))
    have hHm1 : IntegrableOn H_minus E volume :=
      memLp_one_iff_integrable.mp ((hHm_m2.restrict E).mono_exponent (by norm_num))
    have hint_bdd_mul : ∀ {f : ℝ → ℂ} {B : ℝ} {q : ℝ → ℂ},
        StronglyMeasurable f → (∀ x, ‖f x‖ ≤ B) → IntegrableOn q E volume →
        IntegrableOn (fun x ↦ f x * q x) E volume := fun {f B q} hf hB hq ↦
      (hq.norm.const_mul (max B 0)).mono'
        (hf.aestronglyMeasurable.restrict.mul hq.aestronglyMeasurable)
        (.of_forall fun x ↦ by
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_right ((hB x).trans (le_max_left _ _)) (norm_nonneg _))
    have hpair_zero : ∫ x in E, (h_plus j x * H_plus x - h_minus j x * H_minus x) = 0 := by
      have hterm_int : ∀ k : Fin N, IntegrableOn
          (fun x ↦ α_plus j k x * (F_plus k x * H_plus x) -
            α_minus j k x * (F_minus k x * H_minus x)) E volume := fun k ↦
        (hint_bdd_mul (B := M_a) ((hα_sm j k).1.mul (hFp_sm k)) (fun x ↦ by
          dsimp only [Pi.mul_apply]; rw [norm_mul]
          exact (mul_le_mul (hα_le j k x).1 (hF_b_le k x).1 (norm_nonneg _) hMa_nn).trans_eq
            (mul_one _)) hHp1).congr_fun (fun _ _ ↦ by dsimp only [Pi.mul_apply]; ring)
            hE.measurableSet |>.sub <|
        (hint_bdd_mul (B := M_a) ((hα_sm j k).2.mul (hFm_sm k)) (fun x ↦ by
          dsimp only [Pi.mul_apply]; rw [norm_mul]
          exact (mul_le_mul (hα_le j k x).2 (hF_b_le k x).2 (norm_nonneg _) hMa_nn).trans_eq
            (mul_one _)) hHm1).congr_fun (fun _ _ ↦ by dsimp only [Pi.mul_apply]; ring)
            hE.measurableSet
      have hgb_int : IntegrableOn
          (fun x ↦ g_b j x * H_plus x - starRingEnd ℂ (g_b j x) * H_minus x) E volume :=
        (hint_bdd_mul (B := C_disk) (hgb_sm j) (hgb_le j) hHp1).sub
          (hint_bdd_mul (B := C_disk) (Complex.continuous_conj.comp_stronglyMeasurable (hgb_sm j))
            (fun x ↦ by rw [RCLike.norm_conj]; exact hgb_le j x)
            hHm1)
      have hsub_eq : ∀ x, h_plus j x * H_plus x - h_minus j x * H_minus x =
          (g_b j x * H_plus x - starRingEnd ℂ (g_b j x) * H_minus x) -
          ∑ k : Fin N, (α_plus j k x * (F_plus k x * H_plus x) -
            α_minus j k x * (F_minus k x * H_minus x)) := fun x ↦ by
        dsimp only [h_plus, h_minus]
        rw [sub_mul, sub_mul, Finset.sum_mul, Finset.sum_mul, Finset.sum_sub_distrib]
        have h1 : ∑ k : Fin N, α_plus j k x * (F_plus k x * H_plus x) =
            ∑ k : Fin N, F_plus k x * α_plus j k x * H_plus x :=
          Finset.sum_congr rfl fun _ _ ↦ by ring
        have h2 : ∑ k : Fin N, α_minus j k x * (F_minus k x * H_minus x) =
            ∑ k : Fin N, F_minus k x * α_minus j k x * H_minus x :=
          Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [h1, h2]; ring
      simp_rw [hsub_eq]
      rw [integral_sub hgb_int (integrable_finsetSum _ fun k _ ↦ hterm_int k),
        integral_finsetSum _ fun k _ ↦ hterm_int k, hgreen_j]
      have hsum_eq : ∑ k : Fin N, ∫ x in E,
          (α_plus j k x * (F_plus k x * H_plus x) - α_minus j k x * (F_minus k x * H_minus x)) =
          ∑ k : Fin N, ((2 * Complex.I) * (∫ z in UHP, b j k z * F k z * H z) +
            (2 * Complex.I) *
              (∫ z in UHP, starRingEnd ℂ (b j k z) * F k (starRingEnd ℂ z) *
                H (starRingEnd ℂ z))) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [hα_FH k]
        simp_rw [mul_assoc]
      rw [hsum_eq, sub_self]
    -- Apply Hilbert skew-symmetry (`integral_mul_riesz1D`) to rewrite hpair_zero as ∫_E w * φ = 0
    have hφ_zero_compl : ∀ t ∉ E, φ t = 0 := fun t ht ↦
      image_eq_zero_of_notMem_tsupport fun hts ↦ ht (interior_subset (hφ_sub hts))
    have hφC_ind : E.indicator φC = φC := by
      ext t; by_cases ht : t ∈ E
      · exact Set.indicator_of_mem ht _
      · rw [Set.indicator_of_notMem ht]; simp [φC, hφ_zero_compl t ht]
    have hexpand : ∀ x ∈ E, h_plus j x * H_plus x - h_minus j x * H_minus x =
        u j x * φC x +
          (Complex.I / 2) * (ψ j x * hilbertTransform1D (hmem_φ.toLp _) x) := fun x hx ↦ by
      dsimp only [H_plus, H_minus, u, ψ]
      rw [Set.indicator_of_mem hx]; ring
    have huφ_int : IntegrableOn (fun x ↦ u j x * φC x) E volume :=
      hint_bdd_mul (B := M₀) (((hhp_sm j).add (hhm_sm j)).const_mul _) (fun x ↦ by
        dsimp only [u]
        rw [norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
        linarith [(norm_add_le _ _).trans (add_le_add (hhp_le j x) (hhm_le j x))])
        (memLp_one_iff_integrable.mp
          ((hmem_φ.ae_eq (.of_forall fun t ↦ congrFun hφC_ind t)).restrict E |>.mono_exponent
            (by norm_num)))
    have hψR_int : IntegrableOn
        (fun x ↦ (Complex.I / 2) * (ψ j x * hilbertTransform1D (hmem_φ.toLp _) x)) E volume :=
      (hint_bdd_mul (B := 2 * M₀) (hψ_sm j) (hψ_bd j)
        (memLp_one_iff_integrable.mp
          (((Lp.memLp (hilbertTransform1D (hmem_φ.toLp _))).restrict E).mono_exponent
            (by norm_num)))).const_mul _
    rw [setIntegral_congr_fun hE.measurableSet hexpand, integral_add huφ_int hψR_int,
      integral_const_mul] at hpair_zero
    have hskew : ∫ x in E, ψ j x * hilbertTransform1D (hmem_φ.toLp _) x =
        -∫ x in E, hilbertTransform1D ((hmem_ψ j).toLp _) x * φC x := by
      have hL : ∫ x in E, ψ j x * hilbertTransform1D (hmem_φ.toLp _) x =
          ∫ x : ℝ, ((hmem_ψ j).toLp _ : ℝ → ℂ) x *
            (hilbertTransform1D (hmem_φ.toLp _) : ℝ → ℂ) x := by
        rw [← integral_indicator hE.measurableSet]
        refine integral_congr_ae ((hmem_ψ j).coeFn_toLp.mono fun x hx ↦ ?_)
        dsimp only
        rw [hx]
        by_cases hxE : x ∈ E <;> simp [hxE]
      have hR : ∫ x : ℝ, (hilbertTransform1D ((hmem_ψ j).toLp _) : ℝ → ℂ) x *
            ((hmem_φ.toLp _) : ℝ → ℂ) x =
          ∫ x in E, hilbertTransform1D ((hmem_ψ j).toLp _) x * φC x := by
        rw [← integral_indicator hE.measurableSet]
        refine integral_congr_ae (hmem_φ.coeFn_toLp.mono fun x hx ↦ ?_)
        dsimp only
        rw [hx]
        by_cases hxE : x ∈ E <;> simp [hxE]
      rw [hL, integral_mul_riesz1D ((hmem_ψ j).toLp _) (hmem_φ.toLp _), hR]
    rw [hskew, mul_neg] at hpair_zero
    have hRφ_int : IntegrableOn
        (fun x ↦ (Complex.I / 2) * (hilbertTransform1D ((hmem_ψ j).toLp _) x * φC x))
        E volume := by
      obtain ⟨M_φ, hMφ_nn, hMφ_bd⟩ := exists_bound_of_continuous_hasCompactSupport
        hφ_diff.continuous hφ_supp
      refine (hint_bdd_mul (B := M_φ)
        (Complex.continuous_ofReal.comp hφ_diff.continuous).stronglyMeasurable
        (fun x ↦ by
          dsimp only [Function.comp_apply]; rw [Complex.norm_real, Real.norm_eq_abs]
          exact hMφ_bd x)
        (memLp_one_iff_integrable.mp
          (((Lp.memLp (hilbertTransform1D ((hmem_ψ j).toLp _))).restrict E).mono_exponent
            (by norm_num)))).congr_fun (fun _ _ ↦ mul_comm _ _) hE.measurableSet |>.const_mul _
    rw [← sub_eq_add_neg, ← integral_const_mul, ← integral_sub huφ_int hRφ_int] at hpair_zero
    refine (integral_congr_ae (.of_forall fun x ↦ ?_)).trans hpair_zero
    dsimp only [w, φC]; ring
  choose c hc_ae using hex_const
  let g : Fin N → ℂ → ℂ := fun j z ↦ c j + cauchyE E (ψ j) z
  let gp : Fin N → ℝ → ℂ := fun j x ↦
    c j + (1 / 2 : ℂ) * E.indicator (ψ j) x +
      (Complex.I / 2) * hilbertTransform1D ((hmem_ψ j).toLp _) x
  let gm : Fin N → ℝ → ℂ := fun j x ↦
    c j - (1 / 2 : ℂ) * E.indicator (ψ j) x +
      (Complex.I / 2) * hilbertTransform1D ((hmem_ψ j).toLp _) x
  have hgp_eq : ∀ j, gp j =ᵐ[volume.restrict E] h_plus j := fun j ↦ by
    filter_upwards [hc_ae j, ae_restrict_mem hE.measurableSet] with x hcx hxE
    dsimp only [gp]
    rw [Set.indicator_of_mem hxE, ← hcx]
    dsimp only [u, ψ]; ring
  have hgm_eq : ∀ j, gm j =ᵐ[volume.restrict E] h_minus j := fun j ↦ by
    filter_upwards [hc_ae j, ae_restrict_mem hE.measurableSet] with x hcx hxE
    dsimp only [gm]
    rw [Set.indicator_of_mem hxE, ← hcx]
    dsimp only [u, ψ]; ring
  have hg_le : ∀ j, ∀ z ∈ Ω, ‖g j z‖ ≤ M₀ := fun j ↦
    cauchyE_norm_le_of_ae_boundary_le hE hE_pos hM₀_nn (hψ_sm j) (hψ_bd j) (hmem_ψ j) (by
      filter_upwards [hgp_eq j, hgm_eq j] with x hpx hmx
      exact ⟨by change ‖gp j x‖ ≤ M₀; rw [hpx]; exact hhp_le j x,
        by change ‖gm j x‖ ≤ M₀; rw [hmx]; exact hhm_le j x⟩)
  have hg_hol : ∀ j, IsBoundedHolomorphicOn Ω (g j) := fun j ↦
    ⟨(differentiableOn_const (c j)).add (differentiableOn_cauchyE hE
      (memLp_one_iff_integrable.mp (MemLp.of_bound (hψ_sm j).aestronglyMeasurable.restrict
        (2 * M₀) (.of_forall (hψ_bd j))))), M₀, hM₀_nn, hg_le j⟩
  have hg_bv : ∀ j, HasL2BoundaryValues E (g j) (gp j) (gm j) := fun j ↦
    (hasL2BoundaryValues_def ..).2 ⟨c j, ψ j, hmem_ψ j, fun _ _ ↦ rfl,
      .of_forall fun _ ↦ rfl, .of_forall fun _ ↦ rfl⟩
  refine ⟨hM₀_nn, g, hg_hol, hg_le, fun z hz ↦ ?_⟩
  -- W = (∑ j, F j * g j) - 1 has zero boundary traces a.e. on E, hence vanishes on Ω
  let W : ℂ → ℂ := fun w ↦ (∑ j : Fin N, F j w * g j w) - 1
  have hW_hol : IsBoundedHolomorphicOn Ω W := by
    have hdiff : DifferentiableOn ℂ W Ω :=
      (DifferentiableOn.fun_sum fun j _ ↦
        (hF_hol j).differentiableOn.mul (hg_hol j).differentiableOn).sub (differentiableOn_const 1)
    refine ⟨hdiff, (N : ℝ) * M₀ + 1, by positivity, fun w hw ↦ ?_⟩
    refine (norm_sub_le _ _).trans (add_le_add ?_ (by simp))
    calc ‖∑ j : Fin N, F j w * g j w‖
        ≤ ∑ j : Fin N, ‖F j w * g j w‖ := norm_sum_le _ _
      _ ≤ ∑ _j : Fin N, M₀ := Finset.sum_le_sum fun j _ ↦ by
            rw [norm_mul]
            exact (mul_le_mul (hF_le j w hw) (hg_le j w hw) (norm_nonneg _) zero_le_one).trans
              (by rw [one_mul])
      _ = (N : ℝ) * M₀ := by simp
  have hW_bv : HasL2BoundaryValues E W
      (fun x ↦ (∑ j : Fin N, F_plus j x * gp j x) - 1)
      (fun x ↦ (∑ j : Fin N, F_minus j x * gm j x) - 1) :=
    hasL2BoundaryValues_sub hE
      (hasL2BoundaryValues_finset_sum hE Finset.univ
        (fun j w ↦ F j w * g j w) (fun j x ↦ F_plus j x * gp j x) (fun j x ↦ F_minus j x * gm j x)
        fun j _ ↦ hasL2BoundaryValues_mul hE (hF_hol j) (hg_hol j) (hF_bv j) (hg_bv j))
      (hasL2BoundaryValues_const E 1)
  have hW_bd0 : ∀ᵐ x ∂(volume.restrict E),
      ‖(∑ j : Fin N, F_plus j x * gp j x) - 1‖ ≤ 0 ∧
      ‖(∑ j : Fin N, F_minus j x * gm j x) - 1‖ ≤ 0 := by
    have hall_p : ∀ᵐ x ∂(volume.restrict E), ∀ j : Fin N, gp j x = h_plus j x :=
      ae_all_iff.mpr hgp_eq
    have hall_m : ∀ᵐ x ∂(volume.restrict E), ∀ j : Fin N, gm j x = h_minus j x :=
      ae_all_iff.mpr hgm_eq
    filter_upwards [ae_restrict_of_ae hh_bez_plus, ae_restrict_of_ae hh_bez_minus,
      hall_p, hall_m] with x hbp hbm hxp hxm
    simp [hxp, hxm, hbp, hbm]
  exact sub_eq_zero.mp (norm_le_zero_iff.mp
    (norm_le_of_ae_boundary_le hE hE_pos le_rfl hW_hol hW_bv hW_bd0 z hz))

/-! ### Section 4: General Real Denjoy Corona Theorem -/

public section

/-- Garnett–Jones Denjoy corona theorem for all nonempty compact $K \subseteq \mathbb{R}$,
parametrized by the Garnett–Jones Carleson embedding theorem. -/
theorem garnettJones_denjoy_corona_real_of_embedding
    (hCarlEmb : ∀ {ε₁ : ℝ}, 0 < ε₁ → ε₁ < 1 →
      ∃ C : ℝ, 0 < C ∧
        ∀ (E : Set ℝ), IsCompact E → 0 < volume E →
          ∀ (μ : Measure ℂ) (M : ℝ), IsFiniteMeasure μ → IsCarlesonMeasureUHP μ M →
            (∀ᵐ w ∂μ, 0 < w.im ∧ ε₁ ≤ harmonicMeasureUHP E w) →
            ∀ (H : ℂ → ℂ) (H_plus H_minus : ℝ → ℂ),
              IsBoundedHolomorphicOn (Complex.ofReal '' E)ᶜ H →
              HasL2BoundaryValues E H H_plus H_minus →
              ∫ w, ‖H w‖ ∂μ ≤
                C * M * ((∫ x in E, ‖H_plus x‖) + ∫ x in E, ‖H_minus x‖))
    {n : ℕ} (hn : 0 < n) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ K : Set ℝ, IsCompact K → K.Nonempty →
        ∀ f : Fin n → ℂ → ℂ, IsCoronaTupleOn (Complex.ofReal '' K)ᶜ δ f →
          HasCoronaBezoutSolutionOn (Complex.ofReal '' K)ᶜ C f := by
  have hN : 0 < 2 * (n * n) := by positivity
  have hδ' : 0 < δ ^ 2 / 2 := by positivity
  obtain ⟨M₀, hM₀_nn, hsym⟩ := denjoy_corona_regular_realSymmetric hCarlEmb hN hδ'
  refine ⟨2 * (n : ℝ) * M₀, by positivity, fun K hK hKne f hf ↦ ?_⟩
  refine denjoy_corona_of_regular hn hδ (by positivity) ?_ hK hKne hf
  intro E hE hE_pos hfr g hg
  obtain ⟨F, hF_cor, hF_sym, hF_lift⟩ := denjoy_realSymmetric_reduction hn hδ hg
  exact hF_lift M₀ (hsym E hE hE_pos hfr F hF_cor hF_sym)

/-- **Garnett–Jones Denjoy corona theorem** on $\mathbb{C} \setminus K$ for every nonempty compact
real set $K \subseteq \mathbb{R}$. -/
theorem garnettJones_denjoy_corona_real {n : ℕ} (hn : 0 < n) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ K : Set ℝ, IsCompact K → K.Nonempty →
        ∀ f : Fin n → ℂ → ℂ, IsCoronaTupleOn (Complex.ofReal '' K)ᶜ δ f →
          HasCoronaBezoutSolutionOn (Complex.ofReal '' K)ᶜ C f :=
  garnettJones_denjoy_corona_real_of_embedding
    (fun h1 h2 ↦ denjoy_carleson_embedding h1 h2) hn hδ

end

end Complex.Denjoy
