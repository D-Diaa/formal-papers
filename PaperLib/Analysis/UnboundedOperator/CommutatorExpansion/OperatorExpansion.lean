/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.UnboundedOperator.CommutatorExpansion.OperatorHelfferSjostrand
public import PaperLib.Analysis.UnboundedOperator.CommutatorExpansion.RescaledCalculus
public import PaperLib.Analysis.UnboundedOperator.CommutatorExpansion.Resolvent
public import PaperLib.Analysis.UnboundedOperator.CommutatorExpansion.WeightedAlmostAnalytic

import PaperLib.Analysis.UnboundedOperator.CommutatorExpansion.WeightedHelfferSjostrand

/-!
# Asymptotic Helffer–Sjöstrand Commutator Expansions

This module proves domain preservation and asymptotic commutator expansions for
`[A, f((X - a) / s)]` and `[W, f((X - a) / s)]` in inverse powers of `s > 0` up to order `s⁻ⁿ`,
for unbounded self-adjoint operators `A` and bounded operators `W` with bounded iterated
commutators with `X`, together with adjoint parity of iterated commutators and a non-commuting
Pauli witness on `WithLp 2 (ℂ × ℂ)`.

## Main declarations

* `LinearPMap.rescaledSpectralOp_mem_domain_of_isSelfAdjoint`: invariance of `A.domain` under
  `rescaledSpectralOp X hX f a s` for `C^{n+2}` symbols with Japanese-bracket derivative
  integrability.
* `LinearPMap.adjoint_iteratedCommutator_of_isSelfAdjoint`: adjoint parity
  `(B k).adjoint = (-1)^k • B k`.
* `LinearPMap.commutator_expansion_selfAdjoint`,
  `LinearPMap.commutator_expansion_selfAdjoint_right`: left-ordered and right-ordered asymptotic
  commutator expansions for unbounded self-adjoint `A`.
* `LinearPMap.commutator_expansion_clm`, `LinearPMap.commutator_expansion_clm_right`:
  left-ordered and right-ordered asymptotic commutator expansions for bounded `W : E →L[ℂ] E`.
* `HelfferSjostrand.commutator_expansion_pauli_witness`: non-commuting `WithLp 2 (ℂ × ℂ)` witness.

## Source correspondence

* W. Hunziker and I. M. Sigal (2000), *Time-dependent scattering theory of $n$-body quantum
  systems*, Rev. Math. Phys. 12(8), 1033–1084, Appendix B.
* E. B. Davies (1995), *Spectral Theory and Differential Operators*, Cambridge Univ. Press, §2.2.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set Topology TauCeti
open scoped InnerProductSpace LinearPMap ENNReal BigOperators

namespace LinearPMap

section CommutatorExpansion

open HelfferSjostrand
  (integrable_norm_dbarWeightedAlmostAnalyticExt_mul_inv_pow_of_hasCompactSupport)

private lemma prod_snd_eq_zero_null :
    ((volume : Measure ℝ).prod volume) {q : ℝ × ℝ | q.2 = 0} = 0 := by
  rw [show {q : ℝ × ℝ | q.2 = 0} = Set.univ ×ˢ ({0} : Set ℝ) from by ext q; simp,
    Measure.prod_prod, measure_singleton, mul_zero]

private lemma ae_snd_ne_zero :
    ∀ᵐ q : ℝ × ℝ ∂((volume : Measure ℝ).prod volume), q.2 ≠ 0 :=
  ae_iff.mpr (by simpa [ne_eq, not_not] using prod_snd_eq_zero_null)

private lemma aestronglyMeasurable_of_continuousOn_offReal {F : Type*} [TopologicalSpace F]
    [TopologicalSpace.PseudoMetrizableSpace F] {g : ℝ × ℝ → F}
    (hg : ContinuousOn g {q : ℝ × ℝ | q.2 ≠ 0}) :
    AEStronglyMeasurable g ((volume : Measure ℝ).prod volume) := by
  have hS : MeasurableSet {q : ℝ × ℝ | q.2 ≠ 0} :=
    (isOpen_ne_fun continuous_snd continuous_const).measurableSet
  have hrest : ((volume : Measure ℝ).prod volume).restrict {q : ℝ × ℝ | q.2 ≠ 0} =
      (volume : Measure ℝ).prod volume :=
    Measure.restrict_eq_self_of_ae_mem ae_snd_ne_zero
  exact hrest ▸ hg.aestronglyMeasurable hS

private lemma iteratedDeriv_ofReal (k : ℕ) (f : ℝ → ℝ) (x : ℝ) :
    iteratedDeriv k (fun t : ℝ ↦ (f t : ℂ)) x = ((iteratedDeriv k f x : ℝ) : ℂ) := by
  induction k generalizing f x with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ', iteratedDeriv_succ']
    let df : ℝ → ℝ := deriv f
    have hderiv : deriv (fun t : ℝ ↦ (f t : ℂ)) = fun t : ℝ ↦ (df t : ℂ) := by
      ext t
      by_cases hf' : DifferentiableAt ℝ f t
      · exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hf'.hasDerivAt).deriv
      · have hnot : ¬ DifferentiableAt ℝ (fun u : ℝ ↦ (f u : ℂ)) t := by
          intro hC
          have hre : DifferentiableAt ℝ (fun u : ℝ ↦ Complex.re (f u : ℂ)) t :=
            Complex.reCLM.differentiableAt.comp t hC
          exact hf' (by simpa using hre)
        dsimp only [df]
        rw [deriv_zero_of_not_differentiableAt hf', deriv_zero_of_not_differentiableAt hnot,
          Complex.ofReal_zero]
    rw [hderiv, ih df x]

private lemma norm_iteratedDeriv_ofReal (k : ℕ) (f : ℝ → ℝ) (x : ℝ) :
    ‖iteratedDeriv k (fun t : ℝ ↦ (f t : ℂ)) x‖ = |iteratedDeriv k f x| := by
  rw [iteratedDeriv_ofReal k f x, Complex.norm_real, Real.norm_eq_abs]

private lemma hfC_int_of_real {m : ℕ} {f : ℝ → ℝ} {e : ℕ → ℤ}
    (hf_int : ∀ k ∈ Finset.range m,
      Integrable (fun x : ℝ ↦ HelfferSjostrand.japScalar x ^ (e k) * |iteratedDeriv k f x|)) :
    ∀ k ∈ Finset.range m,
      Integrable (fun x : ℝ ↦ HelfferSjostrand.japScalar x ^ (e k) *
        ‖iteratedDeriv k (fun t : ℝ ↦ (f t : ℂ)) x‖) :=
  fun k hk ↦ by simpa only [norm_iteratedDeriv_ofReal] using hf_int k hk

private lemma exists_bound_iteratedDeriv_le_of_hyp {n : ℕ} {f : ℝ → ℝ}
    (hf : ContDiff ℝ (n + 2) f)
    (hf_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℝ, |f x| ≤ M)
    (hf_int : ∀ k ∈ Finset.range (n + 3),
      Integrable (fun x : ℝ ↦ HelfferSjostrand.japScalar x ^ ((k : ℤ) - 2) * |iteratedDeriv k f x|))
    {j : ℕ} (hjn : j ≤ n + 1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x : ℝ, |iteratedDeriv j f x| ≤ B := by
  rcases Nat.eq_zero_or_pos j with rfl | hj_pos
  · simpa only [iteratedDeriv_zero] using hf_bdd
  · obtain ⟨B, hB0, hB⟩ := HelfferSjostrand.exists_bound_iteratedDeriv_of_integrable_japScalar
      (Complex.ofRealCLM.contDiff.comp hf) (hfC_int_of_real hf_int) hj_pos hjn
    refine ⟨B, hB0, fun x ↦ ?_⟩
    rw [← norm_iteratedDeriv_ofReal]
    exact hB x

private lemma hasCompactSupport_hsCutoff_mul (f : ℝ → ℂ) {R : ℝ} (hR : R ≠ 0) :
    HasCompactSupport (fun x : ℝ ↦ f x * (HelfferSjostrand.hsCutoff (x / R) : ℂ)) := by
  obtain ⟨M, hM⟩ := HelfferSjostrand.hasCompactSupport_hsCutoff.isBounded.subset_closedBall (0 : ℝ)
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc (a := -(max M 0 * |R|)) (b := max M 0 * |R|)) fun x hx ↦ ?_
  have hφ0 : HelfferSjostrand.hsCutoff (x / R) ≠ 0 := fun h0 ↦ hx (by simp [h0])
  have hxM : |x / R| ≤ M := by
    simpa only [Metric.mem_closedBall, Real.dist_eq, sub_zero] using
      hM (subset_tsupport HelfferSjostrand.hsCutoff hφ0)
  have hRpos : 0 < |R| := abs_pos.mpr hR
  rw [abs_div] at hxM
  exact abs_le.mp (calc |x| = |x| / |R| * |R| := by field_simp [hRpos.ne']
    _ ≤ M * |R| := mul_le_mul_of_nonneg_right hxM hRpos.le
    _ ≤ max M 0 * |R| := mul_le_mul_of_nonneg_right (le_max_left _ _) hRpos.le)

private lemma hsCutoff_approx_cd_and_supp {m : ℕ} {f : ℝ → ℝ} (hf : ContDiff ℝ m f) (N : ℕ) :
    ContDiff ℝ m (fun t : ℝ ↦ f t * HelfferSjostrand.hsCutoff (t / ((N : ℝ) + 1))) ∧
      HasCompactSupport (fun t : ℝ ↦ f t * HelfferSjostrand.hsCutoff (t / ((N : ℝ) + 1))) := by
  have hpos : (0 : ℝ) < (N : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) N]
  have hcd : ContDiff ℝ m (fun t : ℝ ↦ f t * HelfferSjostrand.hsCutoff (t / ((N : ℝ) + 1))) :=
    hf.mul ((HelfferSjostrand.hsCutoff_contDiff.of_le (WithTop.coe_le_coe.mpr le_top)).comp
      (contDiff_id.div_const ((N : ℝ) + 1)))
  have hsuppC := hasCompactSupport_hsCutoff_mul (fun t : ℝ ↦ (f t : ℂ)) hpos.ne'
  refine ⟨hcd, HasCompactSupport.of_support_subset_isCompact hsuppC fun x hx ↦ subset_tsupport _ ?_⟩
  intro h0; apply hx
  simpa using congrArg Complex.re h0

private def commutatorRemainderConst (n : ℕ) (f : ℝ → ℝ) : ℝ :=
  (Real.pi)⁻¹ *
    ∫ q : ℝ × ℝ,
      ‖HelfferSjostrand.dbarWeightedAlmostAnalyticExt (n + 1) (fun t : ℝ ↦ (f t : ℂ)) q.1 q.2‖ *
        |q.2|⁻¹ ^ (n + 1) ∂(volume.prod volume)

private lemma commutatorRemainderConst_nonneg (n : ℕ) (f : ℝ → ℝ) :
    0 ≤ commutatorRemainderConst n f :=
  mul_nonneg (inv_nonneg.mpr Real.pi_pos.le)
    (integral_nonneg fun _ ↦ mul_nonneg (norm_nonneg _) (by positivity))

private lemma star_hsTerm_coeff (k : ℕ) (hk : 1 ≤ k) (s : ℝ) :
    star ((-1 : ℂ) ^ (k - 1) * (s⁻¹ : ℂ) ^ k / (Nat.factorial k : ℂ)) * (-1 : ℂ) ^ k =
      -((s⁻¹ : ℂ) ^ k / (Nat.factorial k : ℂ)) := by
  have hconj : star ((-1 : ℂ) ^ (k - 1) * (s⁻¹ : ℂ) ^ k / (Nat.factorial k : ℂ)) =
      (-1 : ℂ) ^ (k - 1) * (s⁻¹ : ℂ) ^ k / (Nat.factorial k : ℂ) := by
    rw [RCLike.star_def, map_div₀, map_mul, ← Complex.ofReal_one, ← Complex.ofReal_neg,
      ← Complex.ofReal_pow, Complex.conj_ofReal, ← Complex.ofReal_inv,
      ← Complex.ofReal_pow, Complex.conj_ofReal, Complex.conj_natCast]
  have hsign : (-1 : ℂ) ^ (k - 1) * (-1 : ℂ) ^ k = -1 := by
    have hk_eq : (k - 1) + k = 2 * (k - 1) + 1 := by omega
    rw [← pow_add, hk_eq, pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one]
  rw [hconj, div_mul_eq_mul_div, mul_assoc, mul_comm ((s⁻¹ : ℂ) ^ k) ((-1 : ℂ) ^ k),
    ← mul_assoc, hsign]
  ring

private lemma star_inv_pow (n : ℕ) (s : ℝ) : star ((s⁻¹ : ℂ) ^ n) = (s⁻¹ : ℂ) ^ n := by
  rw [RCLike.star_def, ← Complex.ofReal_inv, ← Complex.ofReal_pow, Complex.conj_ofReal]

private lemma star_neg_one_pow (k : ℕ) : star ((-1 : ℂ) ^ k) = (-1 : ℂ) ^ k := by
  rw [RCLike.star_def, ← Complex.ofReal_one, ← Complex.ofReal_neg, ← Complex.ofReal_pow,
    Complex.conj_ofReal]

section CoreHelpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

private lemma norm_dbar_smul_remKernel_le {m n : ℕ} {X : E →ₗ.[ℂ] E} (hX : IsSelfAdjoint X)
    {a s : ℝ} (hs : 0 < s) (q : ℝ × ℝ) (hq : q.2 ≠ 0) (g : ℝ → ℂ) (K : E →L[ℂ] E) :
    ‖HelfferSjostrand.dbarWeightedAlmostAnalyticExt m g q.1 q.2 •
        (rescaledResolvent X hX a s ((q.1 : ℂ) + Complex.I * (q.2 : ℂ)) * K *
          rescaledResolvent X hX a s ((q.1 : ℂ) + Complex.I * (q.2 : ℂ)) ^ n)‖ ≤
      ‖HelfferSjostrand.dbarWeightedAlmostAnalyticExt m g q.1 q.2‖ *
        |q.2|⁻¹ ^ (n + 1) * ‖K‖ := by
  have h1 := norm_rescaledResolvent_pow_le hX (a := a) hs q hq 1
  have hn := norm_rescaledResolvent_pow_le hX (a := a) hs q hq n
  rw [pow_one] at h1
  rw [norm_smul]
  have hprod :
      ‖rescaledResolvent X hX a s ((q.1 : ℂ) + Complex.I * (q.2 : ℂ)) * K *
          rescaledResolvent X hX a s ((q.1 : ℂ) + Complex.I * (q.2 : ℂ)) ^ n‖ ≤
        |q.2|⁻¹ ^ (n + 1) * ‖K‖ := by
    calc ‖rescaledResolvent X hX a s ((q.1 : ℂ) + Complex.I * (q.2 : ℂ)) * K *
            rescaledResolvent X hX a s ((q.1 : ℂ) + Complex.I * (q.2 : ℂ)) ^ n‖
        ≤ (‖rescaledResolvent X hX a s ((q.1 : ℂ) + Complex.I * (q.2 : ℂ))‖ * ‖K‖) *
            ‖rescaledResolvent X hX a s ((q.1 : ℂ) + Complex.I * (q.2 : ℂ)) ^ n‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ (|q.2|⁻¹ ^ 1 * ‖K‖) * |q.2|⁻¹ ^ n :=
          mul_le_mul (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)) hn
            (norm_nonneg _) (mul_nonneg (pow_nonneg (inv_nonneg.mpr (abs_nonneg _)) 1)
              (norm_nonneg _))
      _ = |q.2|⁻¹ ^ (n + 1) * ‖K‖ := by rw [pow_one, pow_succ']; ring
  exact (mul_le_mul_of_nonneg_left hprod (norm_nonneg _)).trans_eq (by ring)

private def commutatorRemainderOp (X : E →ₗ.[ℂ] E) (hX : IsSelfAdjoint X)
    (n : ℕ) (g : ℝ → ℂ) (K : E →L[ℂ] E) (a s : ℝ) : E →L[ℂ] E :=
  (-((-1 : ℂ) ^ (n - 1) / (Real.pi : ℂ))) •
    ∫ q : ℝ × ℝ,
      HelfferSjostrand.dbarWeightedAlmostAnalyticExt (n + 1) g q.1 q.2 •
        (rescaledResolvent X hX a s ((q.1 : ℂ) + Complex.I * (q.2 : ℂ)) * K *
          rescaledResolvent X hX a s ((q.1 : ℂ) + Complex.I * (q.2 : ℂ)) ^ n)
        ∂(volume.prod volume)

private lemma integrable_dbarWeighted_smul_remKernel {n : ℕ}
    {X : E →ₗ.[ℂ] E} (hX : IsSelfAdjoint X) {g : ℝ → ℂ} (hg : ContDiff ℝ (n + 2) g)
    (hg_int : Integrable
      (fun q : ℝ × ℝ ↦
        ‖HelfferSjostrand.dbarWeightedAlmostAnalyticExt (n + 1) g q.1 q.2‖ *
          |q.2|⁻¹ ^ (n + 1))
      ((volume : Measure ℝ).prod volume))
    (K : E →L[ℂ] E) (a : ℝ) {s : ℝ} (hs : 0 < s) :
    Integrable
      (fun q : ℝ × ℝ ↦
        HelfferSjostrand.dbarWeightedAlmostAnalyticExt (n + 1) g q.1 q.2 •
          (rescaledResolvent X hX a s ((q.1 : ℂ) + Complex.I * (q.2 : ℂ)) * K *
            rescaledResolvent X hX a s ((q.1 : ℂ) + Complex.I * (q.2 : ℂ)) ^ n))
      ((volume : Measure ℝ).prod volume) := by
  have hR_cont := continuousOn_rescaledResolvent_offReal X hX a s
  have hmeas : AEStronglyMeasurable
      (fun q : ℝ × ℝ ↦
        HelfferSjostrand.dbarWeightedAlmostAnalyticExt (n + 1) g q.1 q.2 •
          (rescaledResolvent X hX a s ((q.1 : ℂ) + Complex.I * (q.2 : ℂ)) * K *
            rescaledResolvent X hX a s ((q.1 : ℂ) + Complex.I * (q.2 : ℂ)) ^ n))
      ((volume : Measure ℝ).prod volume) :=
    aestronglyMeasurable_of_continuousOn_offReal
      ((HelfferSjostrand.continuous_dbarWeightedAlmostAnalyticExt hg).continuousOn.smul
        ((hR_cont.mul continuous_const.continuousOn).mul
          ((continuous_pow n).comp_continuousOn hR_cont)))
  refine (hg_int.mul_const ‖K‖).mono' hmeas ?_
  filter_upwards [ae_snd_ne_zero] with q hq
  exact norm_dbar_smul_remKernel_le hX hs q hq g K

private lemma norm_commutatorRemainderOp_le_integral {n : ℕ}
    {X : E →ₗ.[ℂ] E} (hX : IsSelfAdjoint X) {g : ℝ → ℂ} (hg : ContDiff ℝ (n + 2) g)
    (hg_int : Integrable
      (fun q : ℝ × ℝ ↦
        ‖HelfferSjostrand.dbarWeightedAlmostAnalyticExt (n + 1) g q.1 q.2‖ *
          |q.2|⁻¹ ^ (n + 1))
      ((volume : Measure ℝ).prod volume))
    (K : E →L[ℂ] E) (a : ℝ) {s : ℝ} (hs : 0 < s) :
    ‖commutatorRemainderOp X hX n g K a s‖ ≤
      (Real.pi)⁻¹ *
        (∫ q : ℝ × ℝ,
          ‖HelfferSjostrand.dbarWeightedAlmostAnalyticExt (n + 1) g q.1 q.2‖ *
            |q.2|⁻¹ ^ (n + 1) ∂(volume.prod volume)) * ‖K‖ := by
  rw [commutatorRemainderOp, norm_smul,
    show ‖-((-1 : ℂ) ^ (n - 1) / (Real.pi : ℂ))‖ = (Real.pi)⁻¹ by
      rw [norm_neg, norm_div, norm_pow, norm_neg, norm_one, one_pow, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le, one_div],
    mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr Real.pi_pos.le)
  rw [← integral_mul_const]
  exact (norm_integral_le_integral_norm _).trans
    (integral_mono_ae (integrable_dbarWeighted_smul_remKernel hX hg hg_int K a hs).norm
      (hg_int.mul_const ‖K‖)
      (ae_snd_ne_zero.mono fun q hq ↦ norm_dbar_smul_remKernel_le hX hs q hq g K))

private lemma norm_commutatorRemainderOp_le {n : ℕ} (hn : 1 ≤ n)
    {X : E →ₗ.[ℂ] E} (hX : IsSelfAdjoint X) {f : ℝ → ℝ} (hf : ContDiff ℝ (n + 2) f)
    (hf_int : ∀ k ∈ Finset.range (n + 3),
      Integrable (fun x : ℝ ↦ HelfferSjostrand.japScalar x ^ ((k : ℤ) - 2) * |iteratedDeriv k f x|))
    (K : E →L[ℂ] E) (a : ℝ) {s : ℝ} (hs : 0 < s) :
    ‖commutatorRemainderOp X hX n (fun t : ℝ ↦ (f t : ℂ)) K a s‖ ≤
      commutatorRemainderConst n f * ‖K‖ := by
  set fC : ℝ → ℂ := fun t ↦ (f t : ℂ)
  have hfC : ContDiff ℝ (n + 2) fC := Complex.ofRealCLM.contDiff.comp hf
  have hint_norm := HelfferSjostrand.integrable_norm_dbarWeightedAlmostAnalyticExt_of_one_le hn hfC
    (hfC_int_of_real hf_int)
  exact (norm_commutatorRemainderOp_le_integral hX hfC hint_norm K a hs).trans_eq
    (by simp [commutatorRemainderConst, fC, mul_assoc])

private lemma tendsto_commutatorRemainderOp_hsCutoff {n : ℕ} (hn : 1 ≤ n)
    {X : E →ₗ.[ℂ] E} (hX : IsSelfAdjoint X) {f : ℝ → ℝ} (hf : ContDiff ℝ (n + 2) f)
    (hf_int : ∀ k ∈ Finset.range (n + 3),
      Integrable (fun x : ℝ ↦ HelfferSjostrand.japScalar x ^ ((k : ℤ) - 2) * |iteratedDeriv k f x|))
    (K : E →L[ℂ] E) (a : ℝ) {s : ℝ} (hs : 0 < s) :
    Tendsto
      (fun N : ℕ ↦ commutatorRemainderOp X hX n
        (fun t : ℝ ↦ ((f t * HelfferSjostrand.hsCutoff (t / ((N : ℝ) + 1)) : ℝ) : ℂ)) K a s)
      atTop
      (𝓝 (commutatorRemainderOp X hX n (fun t : ℝ ↦ (f t : ℂ)) K a s)) := by
  set fC : ℝ → ℂ := fun t ↦ (f t : ℂ)
  have hfC : ContDiff ℝ (n + 2) fC := Complex.ofRealCLM.contDiff.comp hf
  have hfC_int := hfC_int_of_real hf_int
  have hint_f :=
    HelfferSjostrand.integrable_norm_dbarWeightedAlmostAnalyticExt_of_one_le hn hfC hfC_int
  have hint_op_f := integrable_dbarWeighted_smul_remKernel hX hfC hint_f K a hs
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have htend := (HelfferSjostrand.tendsto_integral_norm_dbarWeightedAlmostAnalyticExt_hsCutoff_sub
    hn hfC hfC_int).comp (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
  have hupper : Tendsto
      (fun N : ℕ ↦ (Real.pi)⁻¹ *
        (∫ q : ℝ × ℝ,
          ‖HelfferSjostrand.dbarWeightedAlmostAnalyticExt (n + 1)
              (fun x : ℝ ↦ fC x * (HelfferSjostrand.hsCutoff (x / ((N : ℝ) + 1)) : ℂ) - fC x)
              q.1 q.2‖ * |q.2|⁻¹ ^ (n + 1) ∂(volume.prod volume)) * ‖K‖)
      atTop (𝓝 0) := by
    simpa using (htend.const_mul (Real.pi)⁻¹).mul_const ‖K‖
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
    (fun _ ↦ norm_nonneg _) fun N ↦ ?_
  let gNC : ℝ → ℂ := fun t ↦ fC t * (HelfferSjostrand.hsCutoff (t / ((N : ℝ) + 1)) : ℂ)
  have hgNC_eq : gNC =
      fun t ↦ ((f t * HelfferSjostrand.hsCutoff (t / ((N : ℝ) + 1)) : ℝ) : ℂ) := by
    ext t; simp [gNC, fC]
  have hfN_cs := hsCutoff_approx_cd_and_supp hf N
  have hgNC_cd : ContDiff ℝ (n + 2) gNC := hgNC_eq ▸ Complex.ofRealCLM.contDiff.comp hfN_cs.1
  have hgNC_supp : HasCompactSupport gNC := hgNC_eq ▸ hfN_cs.2.comp_left Complex.ofReal_zero
  have hint_N :=
    HelfferSjostrand.integrable_norm_dbarWeightedAlmostAnalyticExt_mul_inv_pow_of_hasCompactSupport
      (m := n + 1) (p := n) le_rfl hgNC_cd hgNC_supp
  have hint_op_N := integrable_dbarWeighted_smul_remKernel hX hgNC_cd hint_N K a hs
  rw [← hgNC_eq]
  have hsub :
      commutatorRemainderOp X hX n gNC K a s - commutatorRemainderOp X hX n fC K a s =
      commutatorRemainderOp X hX n (fun x : ℝ ↦ gNC x - fC x) K a s := by
    dsimp only [commutatorRemainderOp]
    rw [← smul_sub, ← integral_sub hint_op_N hint_op_f]
    congr 1; refine integral_congr_ae (Eventually.of_forall fun q ↦ ?_); dsimp only
    rw [← sub_smul, ← HelfferSjostrand.dbarWeightedAlmostAnalyticExt_sub hgNC_cd hfC]
  have hint_diff_raw : Integrable
      (fun q : ℝ × ℝ ↦
        ‖HelfferSjostrand.dbarWeightedAlmostAnalyticExt (n + 1)
            (fun x : ℝ ↦ gNC x - fC x) q.1 q.2‖ * |q.2|⁻¹ ^ (n + 1))
      ((volume : Measure ℝ).prod volume) := by
    refine (hint_N.add hint_f).mono'
      ((HelfferSjostrand.continuous_dbarWeightedAlmostAnalyticExt
          (hgNC_cd.sub hfC)).norm.measurable.mul
        (continuous_snd.abs.measurable.inv.pow_const (n + 1))).aestronglyMeasurable
      (Eventually.of_forall fun q ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (by positivity)),
      HelfferSjostrand.dbarWeightedAlmostAnalyticExt_sub hgNC_cd hfC]
    dsimp only [Pi.add_apply]
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (norm_sub_le _ _) (by positivity)
  rw [hsub]
  simpa only [gNC] using norm_commutatorRemainderOp_le_integral hX (hgNC_cd.sub hfC)
    hint_diff_raw K a hs

private def commutatorExpansionRHS (X : E →ₗ.[ℂ] E) (hX : IsSelfAdjoint X)
    (n : ℕ) (B : ℕ → (E →L[ℂ] E)) (g : ℝ → ℝ) (a s : ℝ) : E →L[ℂ] E :=
  (∑ k ∈ Finset.Ico 1 n,
    ((-1 : ℂ) ^ (k - 1) * (s⁻¹ : ℂ) ^ k / (Nat.factorial k : ℂ)) •
      (B k * rescaledSpectralOp X hX (iteratedDeriv k g) a s)) +
    ((s⁻¹ : ℂ) ^ n) • commutatorRemainderOp X hX n (fun t : ℝ ↦ (g t : ℂ)) (B n) a s

private lemma tendsto_commutatorExpansionRHS_apply {n : ℕ} (hn : 1 ≤ n)
    {X : E →ₗ.[ℂ] E} (hX : IsSelfAdjoint X) (B : ℕ → (E →L[ℂ] E))
    {f : ℝ → ℝ} (hf : ContDiff ℝ (n + 2) f)
    (hf_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℝ, |f x| ≤ M)
    (hf_int : ∀ k ∈ Finset.range (n + 3),
      Integrable (fun x : ℝ ↦ HelfferSjostrand.japScalar x ^ ((k : ℤ) - 2) * |iteratedDeriv k f x|))
    (a : ℝ) {s : ℝ} (hs : 0 < s) (u : E) :
    Tendsto
      (fun N : ℕ ↦
        commutatorExpansionRHS X hX n B
          (fun t : ℝ ↦ f t * HelfferSjostrand.hsCutoff (t / ((N : ℝ) + 1))) a s u)
      atTop
      (𝓝 (commutatorExpansionRHS X hX n B f a s u)) := by
  simp only [commutatorExpansionRHS, _root_.add_apply, sum_apply, _root_.smul_apply,
    mul_apply_eq_comp]
  refine (tendsto_finsetSum _ fun k hk ↦ ?_).add ?_
  · have hkn : k < n := (Finset.mem_Ico.mp hk).2
    have hk_cd : (k : WithTop ℕ∞) ≤ (n : WithTop ℕ∞) + 2 := by
      exact_mod_cast (by omega : k ≤ n + 2)
    have hconv := tendsto_rescaledSpectralOp_hsCutoff_apply hX (hf.of_le hk_cd)
      (fun j hj ↦ exists_bound_iteratedDeriv_le_of_hyp hf hf_bdd hf_int (by omega))
      a hs u
    exact (((B k).continuous.tendsto _).comp hconv).const_smul _
  · exact (((ContinuousLinearMap.apply ℂ E u).continuous.tendsto _).comp
      (tendsto_commutatorRemainderOp_hsCutoff hn hX hf hf_int (B n) a hs)).const_smul _

private lemma integrable_dbarWeighted_smul_rescaledResolvent_pow_local {m k : ℕ}
    {X : E →ₗ.[ℂ] E} (hX : IsSelfAdjoint X) {g : ℝ → ℂ} (hg : ContDiff ℝ (m + 1) g)
    (hg_int : Integrable
      (fun q : ℝ × ℝ ↦
        ‖HelfferSjostrand.dbarWeightedAlmostAnalyticExt m g q.1 q.2‖ * |q.2|⁻¹ ^ (k + 1))
      ((volume : Measure ℝ).prod volume))
    (a : ℝ) {s : ℝ} (hs : 0 < s) :
    Integrable
      (fun q : ℝ × ℝ ↦ HelfferSjostrand.dbarWeightedAlmostAnalyticExt m g q.1 q.2 •
        (rescaledResolvent X hX a s ((q.1 : ℂ) + Complex.I * (q.2 : ℂ)) ^ (k + 1)))
      ((volume : Measure ℝ).prod volume) := by
  have hmeas : AEStronglyMeasurable
      (fun q : ℝ × ℝ ↦ HelfferSjostrand.dbarWeightedAlmostAnalyticExt m g q.1 q.2 •
        (rescaledResolvent X hX a s ((q.1 : ℂ) + Complex.I * (q.2 : ℂ)) ^ (k + 1)))
      ((volume : Measure ℝ).prod volume) :=
    aestronglyMeasurable_of_continuousOn_offReal
      ((HelfferSjostrand.continuous_dbarWeightedAlmostAnalyticExt hg).continuousOn.smul
        ((continuous_pow (k + 1)).comp_continuousOn
          (continuousOn_rescaledResolvent_offReal X hX a s)))
  refine hg_int.mono' hmeas ?_
  filter_upwards [ae_snd_ne_zero] with q hq
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (norm_rescaledResolvent_pow_le hX hs q hq (k + 1))
    (norm_nonneg _)

private lemma integral_iterated_commutator_kernel {n : ℕ}
    {X : E →ₗ.[ℂ] E} (hX : IsSelfAdjoint X) (B : ℕ → (E →L[ℂ] E))
    {g : ℝ → ℝ} (hg : ContDiff ℝ (n + 2) g) (hsupp : HasCompactSupport g)
    (a : ℝ) {s : ℝ} (hs : 0 < s) :
    -(1 / (Real.pi : ℂ)) •
      ∫ q : ℝ × ℝ,
        ((∑ k ∈ Finset.Ico 1 n,
          ((-1 : ℂ) ^ (k - 1) * (s⁻¹ : ℂ) ^ k) •
            (B k *
              (HelfferSjostrand.dbarWeightedAlmostAnalyticExt (n + 1)
                (fun t : ℝ ↦ (g t : ℂ)) q.1 q.2 •
                (rescaledResolvent X hX a s ((q.1 : ℂ) + Complex.I * (q.2 : ℂ)) ^ (k + 1))))) +
          ((-1 : ℂ) ^ (n - 1) * (s⁻¹ : ℂ) ^ n) •
            (HelfferSjostrand.dbarWeightedAlmostAnalyticExt (n + 1)
              (fun t : ℝ ↦ (g t : ℂ)) q.1 q.2 •
              (rescaledResolvent X hX a s ((q.1 : ℂ) + Complex.I * (q.2 : ℂ)) * B n *
                rescaledResolvent X hX a s ((q.1 : ℂ) + Complex.I * (q.2 : ℂ)) ^ n)))
        ∂(volume.prod volume) =
      commutatorExpansionRHS X hX n B g a s := by
  set gC : ℝ → ℂ := fun t ↦ (g t : ℂ)
  have hgC : ContDiff ℝ (n + 2) gC := Complex.ofRealCLM.contDiff.comp hg
  have hsuppC : HasCompactSupport gC := hsupp.comp_left Complex.ofReal_zero
  let μ : Measure (ℝ × ℝ) := (volume : Measure ℝ).prod volume
  let termOp : ℕ → ℝ × ℝ → E →L[ℂ] E := fun k q ↦
    ((-1 : ℂ) ^ (k - 1) * (s⁻¹ : ℂ) ^ k) •
      (B k *
        (HelfferSjostrand.dbarWeightedAlmostAnalyticExt (n + 1) gC q.1 q.2 •
          (rescaledResolvent X hX a s ((q.1 : ℂ) + Complex.I * (q.2 : ℂ)) ^ (k + 1))))
  let remKer : ℝ × ℝ → E →L[ℂ] E := fun q ↦
    ((-1 : ℂ) ^ (n - 1) * (s⁻¹ : ℂ) ^ n) •
      (HelfferSjostrand.dbarWeightedAlmostAnalyticExt (n + 1) gC q.1 q.2 •
        (rescaledResolvent X hX a s ((q.1 : ℂ) + Complex.I * (q.2 : ℂ)) * B n *
          rescaledResolvent X hX a s ((q.1 : ℂ) + Complex.I * (q.2 : ℂ)) ^ n))
  have hterm_int : ∀ k ∈ Finset.Ico 1 n, Integrable (termOp k) μ := fun k hk ↦ by
    have hkn : k + 1 ≤ n + 1 := Nat.add_le_add_right (Finset.mem_Ico.mp hk).2.le 1
    have hint_k := integrable_dbarWeighted_smul_rescaledResolvent_pow_local hX hgC
      (integrable_norm_dbarWeightedAlmostAnalyticExt_mul_inv_pow_of_hasCompactSupport
        hkn hgC hsuppC) a hs
    let mulBk : (E →L[ℂ] E) →L[ℂ] (E →L[ℂ] E) := ContinuousLinearMap.mul ℂ (E →L[ℂ] E) (B k)
    exact (mulBk.integrable_comp hint_k).smul ((-1 : ℂ) ^ (k - 1) * (s⁻¹ : ℂ) ^ k)
  have hrem_int : Integrable remKer μ :=
    (integrable_dbarWeighted_smul_remKernel hX hgC
      (integrable_norm_dbarWeightedAlmostAnalyticExt_mul_inv_pow_of_hasCompactSupport
        le_rfl hgC hsuppC) (B n) a hs).smul ((-1 : ℂ) ^ (n - 1) * (s⁻¹ : ℂ) ^ n)
  change -(1 / (Real.pi : ℂ)) • ∫ q : ℝ × ℝ, ((∑ k ∈ Finset.Ico 1 n, termOp k q) + remKer q) ∂μ =
    commutatorExpansionRHS X hX n B g a s
  rw [integral_add (integrable_finsetSum _ hterm_int) hrem_int,
    integral_finsetSum _ hterm_int, smul_add, Finset.smul_sum]
  dsimp only [commutatorExpansionRHS]
  congr 1
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k + 1 ≤ n + 1 := Nat.add_le_add_right (Finset.mem_Ico.mp hk).2.le 1
    have hint_k := integrable_dbarWeighted_smul_rescaledResolvent_pow_local hX hgC
      (integrable_norm_dbarWeightedAlmostAnalyticExt_mul_inv_pow_of_hasCompactSupport
        hkn hgC hsuppC) a hs
    let mulBk : (E →L[ℂ] E) →L[ℂ] (E →L[ℂ] E) := ContinuousLinearMap.mul ℂ (E →L[ℂ] E) (B k)
    have hmul_comm : ∫ q : ℝ × ℝ, termOp k q ∂μ =
        ((-1 : ℂ) ^ (k - 1) * (s⁻¹ : ℂ) ^ k) •
          (B k * ∫ q : ℝ × ℝ,
            HelfferSjostrand.dbarWeightedAlmostAnalyticExt (n + 1) gC q.1 q.2 •
              (rescaledResolvent X hX a s ((q.1 : ℂ) + Complex.I * (q.2 : ℂ)) ^ (k + 1)) ∂μ) := by
      dsimp only [termOp]
      rw [MeasureTheory.integral_smul]
      congr 1
      exact mulBk.integral_comp_comm hint_k
    have hhs_k := helfferSjostrand_rescaledSpectralOp_of_hasCompactSupport hkn hX hg hsupp a hs
    rw [hmul_comm, smul_comm (-(1 / (Real.pi : ℂ))), ← mul_smul_comm, hhs_k,
      mul_smul_comm, smul_smul, div_eq_mul_inv]
  · dsimp only [remKer, commutatorRemainderOp]
    rw [MeasureTheory.integral_smul, smul_smul, smul_smul]
    congr 1; ring

private lemma inner_commutator_hasCompactSupport {A X : E →ₗ.[ℂ] E} (hA : IsSelfAdjoint A)
    (hX : IsSelfAdjoint X) (hX1 : ∀ u : X.domain, ‖(u : E)‖ ^ 2 ≤ RCLike.re ⟪(u : E), X u⟫_ℂ)
    (hTA : ∀ u ∈ A.domain, lowerSemiboundedOneInv X hX hX1 u ∈ A.domain)
    {n : ℕ} (hn : 1 ≤ n) {B : ℕ → (E →L[ℂ] E)} (hB : HasBoundedIteratedCommutators A X n B)
    {g : ℝ → ℝ} (hg : ContDiff ℝ (n + 2) g) (hsupp : HasCompactSupport g)
    (a : ℝ) {s : ℝ} (hs : 0 < s) (u : E) (hu : u ∈ A.domain) (v : A.domain) :
    ⟪A v, rescaledSpectralOp X hX g a s u⟫_ℂ -
        ⟪(v : E), rescaledSpectralOp X hX g a s (A ⟨u, hu⟩)⟫_ℂ =
      ⟪(v : E), commutatorExpansionRHS X hX n B g a s u⟫_ℂ := by
  set gC : ℝ → ℂ := fun t ↦ (g t : ℂ)
  have hgC : ContDiff ℝ (n + 2) gC := Complex.ofRealCLM.contDiff.comp hg
  have hsuppC : HasCompactSupport gC := hsupp.comp_left Complex.ofReal_zero
  have h0_le : 0 + 1 ≤ n + 1 := Nat.add_le_add_right (Nat.zero_le n) 1
  have hhs0 := helfferSjostrand_rescaledSpectralOp_of_hasCompactSupport (k := 0) h0_le hX hg hsupp
    a hs
  simp only [Nat.factorial_zero, Nat.cast_one, inv_one, iteratedDeriv_zero, one_smul] at hhs0
  have hint0 := integrable_dbarWeighted_smul_rescaledResolvent_pow_local hX hgC
    (HelfferSjostrand.integrable_norm_dbarWeightedAlmostAnalyticExt_mul_inv_pow_of_hasCompactSupport
      h0_le hgC hsuppC) a hs
  let μ : Measure (ℝ × ℝ) := (volume : Measure ℝ).prod volume
  let L1 : (E →L[ℂ] E) →L[ℂ] ℂ := (innerSL ℂ (A v)).comp (ContinuousLinearMap.apply ℂ E u)
  let L2 : (E →L[ℂ] E) →L[ℂ] ℂ :=
    (innerSL ℂ (v : E)).comp (ContinuousLinearMap.apply ℂ E (A ⟨u, hu⟩))
  have hL :
      ⟪A v, rescaledSpectralOp X hX g a s u⟫_ℂ -
        ⟪(v : E), rescaledSpectralOp X hX g a s (A ⟨u, hu⟩)⟫_ℂ =
      -(1 / (Real.pi : ℂ)) * ∫ q : ℝ × ℝ,
        (HelfferSjostrand.dbarWeightedAlmostAnalyticExt (n + 1) gC q.1 q.2 *
            ⟪A v, rescaledResolvent X hX a s ((q.1 : ℂ) + Complex.I * (q.2 : ℂ)) u⟫_ℂ -
          HelfferSjostrand.dbarWeightedAlmostAnalyticExt (n + 1) gC q.1 q.2 *
            ⟪(v : E), rescaledResolvent X hX a s ((q.1 : ℂ) + Complex.I * (q.2 : ℂ))
              (A ⟨u, hu⟩)⟫_ℂ) ∂μ := by
    rw [← hhs0, _root_.smul_apply, _root_.smul_apply, inner_smul_right, inner_smul_right,
      ← mul_sub]
    congr 1
    have h1 :
        ⟪A v, (∫ q : ℝ × ℝ,
          HelfferSjostrand.dbarWeightedAlmostAnalyticExt (n + 1) gC q.1 q.2 •
            (rescaledResolvent X hX a s ((q.1 : ℂ) + Complex.I * (q.2 : ℂ)) ^ 1) ∂μ) u⟫_ℂ =
        ∫ q : ℝ × ℝ, HelfferSjostrand.dbarWeightedAlmostAnalyticExt (n + 1) gC q.1 q.2 *
          ⟪A v, rescaledResolvent X hX a s ((q.1 : ℂ) + Complex.I * (q.2 : ℂ)) u⟫_ℂ ∂μ :=
      (L1.integral_comp_comm hint0).symm.trans (integral_congr_ae
        (Eventually.of_forall fun q ↦ by simp [L1, pow_one]))
    have h2 :
        ⟪(v : E), (∫ q : ℝ × ℝ,
          HelfferSjostrand.dbarWeightedAlmostAnalyticExt (n + 1) gC q.1 q.2 •
            (rescaledResolvent X hX a s ((q.1 : ℂ) + Complex.I * (q.2 : ℂ)) ^ 1) ∂μ)
              (A ⟨u, hu⟩)⟫_ℂ =
        ∫ q : ℝ × ℝ, HelfferSjostrand.dbarWeightedAlmostAnalyticExt (n + 1) gC q.1 q.2 *
          ⟪(v : E), rescaledResolvent X hX a s ((q.1 : ℂ) + Complex.I * (q.2 : ℂ))
            (A ⟨u, hu⟩)⟫_ℂ ∂μ :=
      (L2.integral_comp_comm hint0).symm.trans (integral_congr_ae
        (Eventually.of_forall fun q ↦ by simp [L2, pow_one]))
    have hint1 : Integrable (fun q : ℝ × ℝ ↦
        HelfferSjostrand.dbarWeightedAlmostAnalyticExt (n + 1) gC q.1 q.2 *
          ⟪A v, rescaledResolvent X hX a s ((q.1 : ℂ) + Complex.I * (q.2 : ℂ)) u⟫_ℂ) μ :=
      (L1.integrable_comp hint0).congr (Eventually.of_forall fun q ↦ by simp [L1, pow_one])
    have hint2 : Integrable (fun q : ℝ × ℝ ↦
        HelfferSjostrand.dbarWeightedAlmostAnalyticExt (n + 1) gC q.1 q.2 *
          ⟪(v : E), rescaledResolvent X hX a s ((q.1 : ℂ) + Complex.I * (q.2 : ℂ))
            (A ⟨u, hu⟩)⟫_ℂ) μ :=
      (L2.integrable_comp hint0).congr (Eventually.of_forall fun q ↦ by simp [L2, pow_one])
    rw [h1, h2, ← integral_sub hint1 hint2]
  rw [hL]
  let Lv : (E →L[ℂ] E) →L[ℂ] ℂ := (innerSL ℂ (v : E)).comp (ContinuousLinearMap.apply ℂ E u)
  let kerOp : ℝ × ℝ → E →L[ℂ] E := fun q ↦
    (∑ k ∈ Finset.Ico 1 n,
      ((-1 : ℂ) ^ (k - 1) * (s⁻¹ : ℂ) ^ k) •
        (B k *
          (HelfferSjostrand.dbarWeightedAlmostAnalyticExt (n + 1) gC q.1 q.2 •
            (rescaledResolvent X hX a s ((q.1 : ℂ) + Complex.I * (q.2 : ℂ)) ^ (k + 1))))) +
      ((-1 : ℂ) ^ (n - 1) * (s⁻¹ : ℂ) ^ n) •
        (HelfferSjostrand.dbarWeightedAlmostAnalyticExt (n + 1) gC q.1 q.2 •
          (rescaledResolvent X hX a s ((q.1 : ℂ) + Complex.I * (q.2 : ℂ)) * B n *
            rescaledResolvent X hX a s ((q.1 : ℂ) + Complex.I * (q.2 : ℂ)) ^ n))
  have hker_int : Integrable kerOp μ := by
    refine (integrable_finsetSum _ fun k hk ↦ ?_).add ?_
    · have hkn : k + 1 ≤ n + 1 := Nat.add_le_add_right (Finset.mem_Ico.mp hk).2.le 1
      have hint_k := integrable_dbarWeighted_smul_rescaledResolvent_pow_local hX hgC
        (integrable_norm_dbarWeightedAlmostAnalyticExt_mul_inv_pow_of_hasCompactSupport
          hkn hgC hsuppC) a hs
      let mulBk : (E →L[ℂ] E) →L[ℂ] (E →L[ℂ] E) := ContinuousLinearMap.mul ℂ (E →L[ℂ] E) (B k)
      exact (mulBk.integrable_comp hint_k).smul ((-1 : ℂ) ^ (k - 1) * (s⁻¹ : ℂ) ^ k)
    · exact (integrable_dbarWeighted_smul_remKernel hX hgC
        (integrable_norm_dbarWeightedAlmostAnalyticExt_mul_inv_pow_of_hasCompactSupport
          le_rfl hgC hsuppC) (B n) a hs).smul ((-1 : ℂ) ^ (n - 1) * (s⁻¹ : ℂ) ^ n)
  have hae_eq :
      (∫ q : ℝ × ℝ,
        (HelfferSjostrand.dbarWeightedAlmostAnalyticExt (n + 1) gC q.1 q.2 *
            ⟪A v, rescaledResolvent X hX a s ((q.1 : ℂ) + Complex.I * (q.2 : ℂ)) u⟫_ℂ -
          HelfferSjostrand.dbarWeightedAlmostAnalyticExt (n + 1) gC q.1 q.2 *
            ⟪(v : E), rescaledResolvent X hX a s ((q.1 : ℂ) + Complex.I * (q.2 : ℂ))
              (A ⟨u, hu⟩)⟫_ℂ) ∂μ) =
      ∫ q : ℝ × ℝ, Lv (kerOp q) ∂μ := by
    refine integral_congr_ae (ae_snd_ne_zero.mono fun q hq ↦ ?_)
    dsimp only
    set z : ℂ := (q.1 : ℂ) + Complex.I * (q.2 : ℂ)
    have hz : z.im ≠ 0 := by simpa [z] using hq
    have hRu := rescaledResolvent_mem_domain_of_isSelfAdjoint hA hX hX1
      ((hasBoundedIteratedCommutators_iff A X n B).mp hB).1 hTA a hs hz u hu
    have hsym : ⟪A v, rescaledResolvent X hX a s z u⟫_ℂ =
        ⟪(v : E), A ⟨rescaledResolvent X hX a s z u, hRu⟩⟫_ℂ :=
      hA.isFormalAdjoint v ⟨rescaledResolvent X hX a s z u, hRu⟩
    have hiter := iterated_commutator_rescaledResolvent_of_isSelfAdjoint
      hA hX hX1 hB hTA a hs hz hn le_rfl u hu
    rw [hsym, ← mul_sub, ← inner_sub_right, hiter]
    simp only [Lv, kerOp, z, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
      innerSL_apply_apply, _root_.add_apply, sum_apply, _root_.smul_apply, mul_apply_eq_comp,
      ContinuousLinearMap.map_smul, inner_add_right, inner_sum, inner_smul_right]
    rw [mul_add, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun k _ ↦ ?_; ring
    · ring
  rw [hae_eq, Lv.integral_comp_comm hker_int, ← smul_eq_mul, ← Lv.map_smul,
    integral_iterated_commutator_kernel hX B hg hsupp a hs]
  rfl

private lemma selfAdjoint_mem_domain_and_commutator {A X : E →ₗ.[ℂ] E} (hA : IsSelfAdjoint A)
    (hX : IsSelfAdjoint X) (hX1 : ∀ u : X.domain, ‖(u : E)‖ ^ 2 ≤ RCLike.re ⟪(u : E), X u⟫_ℂ)
    (hTA : ∀ u ∈ A.domain, lowerSemiboundedOneInv X hX hX1 u ∈ A.domain)
    {n : ℕ} (hn : 1 ≤ n) {B : ℕ → (E →L[ℂ] E)} (hB : HasBoundedIteratedCommutators A X n B)
    {f : ℝ → ℝ} (hf : ContDiff ℝ (n + 2) f)
    (hf_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℝ, |f x| ≤ M)
    (hf_int : ∀ k ∈ Finset.range (n + 3),
      Integrable (fun x : ℝ ↦ HelfferSjostrand.japScalar x ^ ((k : ℤ) - 2) * |iteratedDeriv k f x|))
    (a : ℝ) {s : ℝ} (hs : 0 < s) (u : E) (hu : u ∈ A.domain) :
    ∃ hw : rescaledSpectralOp X hX f a s u ∈ A.domain,
      A ⟨rescaledSpectralOp X hX f a s u, hw⟩ - rescaledSpectralOp X hX f a s (A ⟨u, hu⟩) =
        commutatorExpansionRHS X hX n B f a s u := by
  let fN : ℕ → ℝ → ℝ := fun N t ↦ f t * HelfferSjostrand.hsCutoff (t / ((N : ℝ) + 1))
  have hinner_lim : ∀ v : A.domain,
      ⟪rescaledSpectralOp X hX f a s (A ⟨u, hu⟩) + commutatorExpansionRHS X hX n B f a s u,
          (v : E)⟫_ℂ =
        ⟪rescaledSpectralOp X hX f a s u, A v⟫_ℂ := fun v ↦ by
    have h0_cd : ContDiff ℝ (0 : ℕ) f := hf.of_le (by positivity)
    have h0_bdd : ∀ j ≤ 0, ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℝ, |iteratedDeriv j f x| ≤ M := by
      intro j hj
      obtain rfl := Nat.eq_zero_of_le_zero hj
      simpa only [iteratedDeriv_zero] using hf_bdd
    have hconv_u : Tendsto (fun N : ℕ ↦ rescaledSpectralOp X hX (fN N) a s u)
        atTop (𝓝 (rescaledSpectralOp X hX f a s u)) := by
      simpa only [iteratedDeriv_zero] using
        tendsto_rescaledSpectralOp_hsCutoff_apply hX h0_cd h0_bdd a hs u
    have hconv_Au : Tendsto (fun N : ℕ ↦ rescaledSpectralOp X hX (fN N) a s (A ⟨u, hu⟩))
        atTop (𝓝 (rescaledSpectralOp X hX f a s (A ⟨u, hu⟩))) := by
      simpa only [iteratedDeriv_zero] using
        tendsto_rescaledSpectralOp_hsCutoff_apply hX h0_cd h0_bdd a hs (A ⟨u, hu⟩)
    have hconv_rhs := tendsto_commutatorExpansionRHS_apply hn hX B hf hf_bdd hf_int a hs u
    have hLHS_lim : Tendsto
        (fun N : ℕ ↦
          ⟪A v, rescaledSpectralOp X hX (fN N) a s u⟫_ℂ -
            ⟪(v : E), rescaledSpectralOp X hX (fN N) a s (A ⟨u, hu⟩)⟫_ℂ)
        atTop
        (𝓝 (⟪A v, rescaledSpectralOp X hX f a s u⟫_ℂ -
          ⟪(v : E), rescaledSpectralOp X hX f a s (A ⟨u, hu⟩)⟫_ℂ)) :=
      (((innerSL ℂ (A v)).continuous.tendsto _).comp hconv_u).sub
        (((innerSL ℂ (v : E)).continuous.tendsto _).comp hconv_Au)
    have hRHS_lim : Tendsto
        (fun N : ℕ ↦ ⟪(v : E), commutatorExpansionRHS X hX n B (fN N) a s u⟫_ℂ)
        atTop
        (𝓝 ⟪(v : E), commutatorExpansionRHS X hX n B f a s u⟫_ℂ) :=
      ((innerSL ℂ (v : E)).continuous.tendsto _).comp hconv_rhs
    have heqN : ∀ N : ℕ,
        ⟪A v, rescaledSpectralOp X hX (fN N) a s u⟫_ℂ -
          ⟪(v : E), rescaledSpectralOp X hX (fN N) a s (A ⟨u, hu⟩)⟫_ℂ =
        ⟪(v : E), commutatorExpansionRHS X hX n B (fN N) a s u⟫_ℂ := fun N ↦
      inner_commutator_hasCompactSupport hA hX hX1 hTA hn hB
        (hsCutoff_approx_cd_and_supp hf N).1 (hsCutoff_approx_cd_and_supp hf N).2 a hs u hu v
    simp_rw [heqN] at hLHS_lim
    have hid := tendsto_nhds_unique hLHS_lim hRHS_lim
    have hadd : ⟪A v, rescaledSpectralOp X hX f a s u⟫_ℂ =
        ⟪(v : E), rescaledSpectralOp X hX f a s (A ⟨u, hu⟩) +
          commutatorExpansionRHS X hX n B f a s u⟫_ℂ := by
      rw [inner_add_right]; linear_combination hid
    calc ⟪rescaledSpectralOp X hX f a s (A ⟨u, hu⟩) + commutatorExpansionRHS X hX n B f a s u,
            (v : E)⟫_ℂ
        = starRingEnd ℂ ⟪(v : E), rescaledSpectralOp X hX f a s (A ⟨u, hu⟩) +
            commutatorExpansionRHS X hX n B f a s u⟫_ℂ := (inner_conj_symm _ _).symm
      _ = starRingEnd ℂ ⟪A v, rescaledSpectralOp X hX f a s u⟫_ℂ := by rw [← hadd]
      _ = ⟪rescaledSpectralOp X hX f a s u, A v⟫_ℂ := inner_conj_symm _ _
  have hmem_adj : rescaledSpectralOp X hX f a s u ∈ A†.domain :=
    LinearPMap.mem_adjoint_domain_of_exists _ ⟨_, hinner_lim⟩
  have hAeq : A† = A := LinearPMap.isSelfAdjoint_def.mp hA
  have hw : rescaledSpectralOp X hX f a s u ∈ A.domain := hAeq ▸ hmem_adj
  have hcongr : A† ⟨rescaledSpectralOp X hX f a s u, hmem_adj⟩ =
      A ⟨rescaledSpectralOp X hX f a s u, hw⟩ := by
    revert hmem_adj hw; rw [hAeq]; intro _ _; rfl
  refine ⟨hw, ?_⟩
  have hadj_val : A† ⟨rescaledSpectralOp X hX f a s u, hmem_adj⟩ =
      rescaledSpectralOp X hX f a s (A ⟨u, hu⟩) + commutatorExpansionRHS X hX n B f a s u :=
    LinearPMap.adjoint_apply_eq hA.dense_domain ⟨rescaledSpectralOp X hX f a s u, hmem_adj⟩
      hinner_lim
  rw [← hcongr, hadj_val, add_sub_cancel_left]

end CoreHelpers

/-- Domain preservation for `rescaledSpectralOp`: if `A` and `X` are self-adjoint with `X ≥ 1`,
`X⁻¹` preserves `A.domain`, and `[A, X]` is a bounded quadratic-form commutator, then
`rescaledSpectralOp X hX f a s` preserves `A.domain` for every `C^{n+2}` (`1 ≤ n`) symbol `f`
satisfying boundedness and Japanese-bracket derivative integrability. -/
theorem rescaledSpectralOp_mem_domain_of_isSelfAdjoint {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {n : ℕ} (hn : 1 ≤ n)
    {f : ℝ → ℝ} (hf : ContDiff ℝ (n + 2) f)
    (hf_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℝ, |f x| ≤ M)
    (hf_int : ∀ k ∈ Finset.range (n + 3),
      Integrable (fun x : ℝ ↦
        HelfferSjostrand.japScalar x ^ ((k : ℤ) - 2) * |iteratedDeriv k f x|))
    {A X : E →ₗ.[ℂ] E} (hA : IsSelfAdjoint A) (hX : IsSelfAdjoint X)
    (hX1 : ∀ u : X.domain, ‖(u : E)‖ ^ 2 ≤ RCLike.re ⟪(u : E), X u⟫_ℂ)
    {B₁ : E →L[ℂ] E} (hB₁ : IsFormCommutator A X B₁)
    (hTA : ∀ u ∈ A.domain, lowerSemiboundedOneInv X hX hX1 u ∈ A.domain)
    (a : ℝ) {s : ℝ} (hs : 0 < s) (u : E) (hu : u ∈ A.domain) :
    rescaledSpectralOp X hX f a s u ∈ A.domain := by
  have hB : HasBoundedIteratedCommutators A X 1 (fun _ ↦ B₁) :=
    (hasBoundedIteratedCommutators_iff A X 1 (fun _ ↦ B₁)).mpr ⟨hB₁, fun _ hk1 hlt ↦ by omega⟩
  have hf3 : ContDiff ℝ ((1 : ℕ) + 2) f :=
    hf.of_le (by exact_mod_cast (by omega : 3 ≤ n + 2))
  have hf_int3 : ∀ k ∈ Finset.range (1 + 3),
      Integrable (fun x : ℝ ↦
        HelfferSjostrand.japScalar x ^ ((k : ℤ) - 2) * |iteratedDeriv k f x|) :=
    fun k hk ↦ hf_int k (Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hk) (by omega)))
  exact (selfAdjoint_mem_domain_and_commutator hA hX hX1 hTA le_rfl hB hf3 hf_bdd hf_int3
    a hs u hu).1

/-- **Left-ordered Helffer–Sjöstrand commutator expansion for unbounded self-adjoint `A`**:
`[A, f((X - a) / s)] u = ∑_{k=1}^{n-1} (-1)^{k-1} s^{-k} / k! (B_k f^{(k)}((X - a) / s)) u +`
`s^{-n} Rem u` on `A.domain`, with `‖Rem‖ ≤ C * ‖B n‖` where `C ≥ 0` depends only on `n` and `f`.
-/
theorem commutator_expansion_selfAdjoint {n : ℕ} (hn : 1 ≤ n)
    {f : ℝ → ℝ} (hf : ContDiff ℝ (n + 2) f)
    (hf_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℝ, |f x| ≤ M)
    (hf_int : ∀ k ∈ Finset.range (n + 3),
      Integrable (fun x : ℝ ↦
        HelfferSjostrand.japScalar x ^ ((k : ℤ) - 2) * |iteratedDeriv k f x|)) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
        {A X : E →ₗ.[ℂ] E} (hA : IsSelfAdjoint A) (hX : IsSelfAdjoint X)
        (hX1 : ∀ u : X.domain, ‖(u : E)‖ ^ 2 ≤ RCLike.re ⟪(u : E), X u⟫_ℂ)
        (hTA : ∀ u ∈ A.domain, lowerSemiboundedOneInv X hX hX1 u ∈ A.domain)
        {B : ℕ → (E →L[ℂ] E)} (hB : HasBoundedIteratedCommutators A X n B)
        (a : ℝ) {s : ℝ} (hs : 0 < s),
        ∃ Rem : E →L[ℂ] E,
          ‖Rem‖ ≤ C * ‖B n‖ ∧
          ∀ (u : E) (hu : u ∈ A.domain),
            A ⟨rescaledSpectralOp X hX f a s u,
                rescaledSpectralOp_mem_domain_of_isSelfAdjoint hn hf hf_bdd hf_int
                  hA hX hX1 ((hasBoundedIteratedCommutators_iff A X n B).mp hB).1
                  hTA a hs u hu⟩ -
              rescaledSpectralOp X hX f a s (A ⟨u, hu⟩) =
              (∑ k ∈ Finset.Ico 1 n,
                ((-1 : ℂ) ^ (k - 1) * (s⁻¹ : ℂ) ^ k / (Nat.factorial k : ℂ)) •
                  (B k * rescaledSpectralOp X hX (iteratedDeriv k f) a s) u) +
                ((s⁻¹ : ℂ) ^ n) • Rem u := by
  refine ⟨commutatorRemainderConst n f, commutatorRemainderConst_nonneg n f,
    fun {E} _ _ _ {A X} hA hX hX1 hTA {B} hB a {s} hs ↦ ?_⟩
  refine ⟨commutatorRemainderOp X hX n (fun t : ℝ ↦ (f t : ℂ)) (B n) a s,
    norm_commutatorRemainderOp_le hn hX hf hf_int (B n) a hs, fun u hu ↦ ?_⟩
  obtain ⟨hw, heq⟩ :=
    selfAdjoint_mem_domain_and_commutator hA hX hX1 hTA hn hB hf hf_bdd hf_int a hs u hu
  have hdom_eq :
      (⟨rescaledSpectralOp X hX f a s u,
        rescaledSpectralOp_mem_domain_of_isSelfAdjoint hn hf hf_bdd hf_int
          hA hX hX1 ((hasBoundedIteratedCommutators_iff A X n B).mp hB).1
          hTA a hs u hu⟩ : A.domain) = ⟨rescaledSpectralOp X hX f a s u, hw⟩ :=
    Subtype.ext rfl
  rw [hdom_eq, heq]
  simp only [commutatorExpansionRHS, _root_.add_apply, sum_apply, _root_.smul_apply]

private lemma dense_inf_domain_of_lowerSemiboundedOneInv {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {A X : E →ₗ.[ℂ] E}
    (hA : IsSelfAdjoint A) (hX : IsSelfAdjoint X)
    (hX1 : ∀ u : X.domain, ‖(u : E)‖ ^ 2 ≤ RCLike.re ⟪(u : E), X u⟫_ℂ)
    (hTA : ∀ u ∈ A.domain, lowerSemiboundedOneInv X hX hX1 u ∈ A.domain) :
    Dense (((A.domain ⊓ X.domain : Submodule ℂ E) : Set E)) := by
  set T := lowerSemiboundedOneInv X hX hX1
  rw [Metric.dense_iff]
  intro x ε hε
  obtain ⟨w, hw_ball, hwX⟩ := Metric.dense_iff.mp hX.dense_domain x (ε / 2) (half_pos hε)
  obtain ⟨z, hz_ball, hzA⟩ := Metric.dense_iff.mp hA.dense_domain (X ⟨w, hwX⟩) (ε / 2)
    (half_pos hε)
  refine ⟨T z, ?_, ⟨hTA z hzA, lowerSemiboundedOneInv_mem_domain X hX hX1 z⟩⟩
  rw [Metric.mem_ball] at hw_ball hz_ball ⊢
  have hTw : T (X ⟨w, hwX⟩) = w := lowerSemiboundedOneInv_apply X hX hX1 ⟨w, hwX⟩
  have hT_le : ‖T‖ ≤ 1 := norm_lowerSemiboundedOneInv_le_one X hX hX1
  have hdist1 : dist (T z) w < ε / 2 := by
    rw [← hTw, dist_eq_norm, ← T.map_sub]
    calc ‖T (z - X ⟨w, hwX⟩)‖
        ≤ ‖T‖ * ‖z - X ⟨w, hwX⟩‖ := T.le_opNorm _
      _ ≤ 1 * ‖z - X ⟨w, hwX⟩‖ := mul_le_mul_of_nonneg_right hT_le (norm_nonneg _)
      _ = dist z (X ⟨w, hwX⟩) := by rw [one_mul, dist_eq_norm]
      _ < ε / 2 := hz_ball
  exact (dist_triangle (T z) w x).trans_lt (by linarith)

/-- Adjoint parity `(B k).adjoint = (-1)^k • B k` (`1 ≤ k ≤ n`) for the iterated commutators of two
self-adjoint operators `A` and `X`. -/
theorem adjoint_iteratedCommutator_of_isSelfAdjoint {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {A X : E →ₗ.[ℂ] E}
    (hA : IsSelfAdjoint A) (hX : IsSelfAdjoint X)
    (hX1 : ∀ u : X.domain, ‖(u : E)‖ ^ 2 ≤ RCLike.re ⟪(u : E), X u⟫_ℂ)
    (hTA : ∀ u ∈ A.domain, lowerSemiboundedOneInv X hX hX1 u ∈ A.domain)
    {n : ℕ} {B : ℕ → (E →L[ℂ] E)} (hB : HasBoundedIteratedCommutators A X n B)
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    (B k).adjoint = (-1 : ℂ) ^ k • B k := by
  induction k with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · have hdn := dense_inf_domain_of_lowerSemiboundedOneInv hA hX hX1 hTA
      have heq_on : ∀ v ∈ ((A.domain ⊓ X.domain : Submodule ℂ E) : Set E),
          (B 1).adjoint v = ((-1 : ℂ) ^ 1 • B 1) v := by
        rintro v ⟨hvA, hvX⟩
        refine hdn.eq_of_inner_right ℂ fun u ⟨huA, huX⟩ ↦ ?_
        have hB₁ := ((hasBoundedIteratedCommutators_iff A X n B).mp hB).1
        have h1 := (isFormCommutator_iff_of_isSelfAdjoint hA X (B 1)).mp hB₁
          u v huA huX hvA hvX
        have h2 := (isFormCommutator_iff_of_isSelfAdjoint hA X (B 1)).mp hB₁
          v u hvA hvX huA huX
        rw [ContinuousLinearMap.adjoint_inner_right, ← inner_conj_symm (B 1 u) v, h2]
        simp only [pow_one, neg_one_smul, _root_.neg_apply, inner_neg_right, h1, _root_.map_sub,
          inner_conj_symm]
        ring
      exact ContinuousLinearMap.ext fun v ↦
        congrFun (Continuous.ext_on hdn (B 1).adjoint.continuous
          ((-1 : ℂ) ^ 1 • B 1).continuous heq_on) v
    · have hm_adj : (B m).adjoint = (-1 : ℂ) ^ m • B m := ih hm_pos (Nat.le_of_succ_le hkn)
      have hm_inv : B m = (-1 : ℂ) ^ m • (B m).adjoint := by
        rw [hm_adj, smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul]
      have hdn := hX.dense_domain
      have heq_on : ∀ v ∈ (X.domain : Set E),
          (B (m + 1)).adjoint v = ((-1 : ℂ) ^ (m + 1) • B (m + 1)) v := by
        intro v hvX
        refine hdn.eq_of_inner_right ℂ fun u huX ↦ ?_
        have hstep := ((hasBoundedIteratedCommutators_iff A X n B).mp hB).2 m hm_pos hkn
        have h1 := (isFormCommutator_toPMap_top_iff (B m) X (B (m + 1))).mp hstep u v huX hvX
        have h2 := (isFormCommutator_toPMap_top_iff (B m) X (B (m + 1))).mp hstep v u hvX huX
        have hsign : starRingEnd ℂ ((-1 : ℂ) ^ m) = (-1 : ℂ) ^ m := by
          rw [← Complex.ofReal_one, ← Complex.ofReal_neg, ← Complex.ofReal_pow,
            Complex.conj_ofReal]
        rw [ContinuousLinearMap.adjoint_inner_right, ← inner_conj_symm (B (m + 1) u) v, h2]
        have ht1 : ⟪X ⟨u, huX⟩, (B m).adjoint v⟫_ℂ = (-1 : ℂ) ^ m * ⟪X ⟨u, huX⟩, B m v⟫_ℂ := by
          rw [hm_adj, _root_.smul_apply, inner_smul_right]
        have ht2 : ⟪B m u, X ⟨v, hvX⟩⟫_ℂ = (-1 : ℂ) ^ m * ⟪(B m).adjoint u, X ⟨v, hvX⟩⟫_ℂ := by
          conv_lhs => rw [hm_inv]
          rw [_root_.smul_apply, inner_smul_left, hsign]
        rw [_root_.smul_apply, inner_smul_right, h1, _root_.map_sub,
          inner_conj_symm, inner_conj_symm, ht1, ht2, pow_succ]
        ring
      exact ContinuousLinearMap.ext fun v ↦
        congrFun (Continuous.ext_on hdn (B (m + 1)).adjoint.continuous
          ((-1 : ℂ) ^ (m + 1) • B (m + 1)).continuous heq_on) v

/-- **Right-ordered Helffer–Sjöstrand commutator expansion for unbounded self-adjoint `A`**:
`[A, f((X - a) / s)] u = ∑_{k=1}^{n-1} (s^{-k} / k!) (f^{(k)}((X - a) / s) B_k) u + s^{-n} Rem' u`
on `A.domain`, with `‖Rem'‖ ≤ C * ‖B n‖` where `C ≥ 0` depends only on `n` and `f`. -/
theorem commutator_expansion_selfAdjoint_right {n : ℕ} (hn : 1 ≤ n)
    {f : ℝ → ℝ} (hf : ContDiff ℝ (n + 2) f)
    (hf_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℝ, |f x| ≤ M)
    (hf_int : ∀ k ∈ Finset.range (n + 3),
      Integrable (fun x : ℝ ↦
        HelfferSjostrand.japScalar x ^ ((k : ℤ) - 2) * |iteratedDeriv k f x|)) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
        {A X : E →ₗ.[ℂ] E} (hA : IsSelfAdjoint A) (hX : IsSelfAdjoint X)
        (hX1 : ∀ u : X.domain, ‖(u : E)‖ ^ 2 ≤ RCLike.re ⟪(u : E), X u⟫_ℂ)
        (hTA : ∀ u ∈ A.domain, lowerSemiboundedOneInv X hX hX1 u ∈ A.domain)
        {B : ℕ → (E →L[ℂ] E)} (hB : HasBoundedIteratedCommutators A X n B)
        (a : ℝ) {s : ℝ} (hs : 0 < s),
        ∃ Rem' : E →L[ℂ] E,
          ‖Rem'‖ ≤ C * ‖B n‖ ∧
          ∀ (u : E) (hu : u ∈ A.domain),
            A ⟨rescaledSpectralOp X hX f a s u,
                rescaledSpectralOp_mem_domain_of_isSelfAdjoint hn hf hf_bdd hf_int
                  hA hX hX1 ((hasBoundedIteratedCommutators_iff A X n B).mp hB).1
                  hTA a hs u hu⟩ -
              rescaledSpectralOp X hX f a s (A ⟨u, hu⟩) =
              (∑ k ∈ Finset.Ico 1 n,
                ((s⁻¹ : ℂ) ^ k / (Nat.factorial k : ℂ)) •
                  (rescaledSpectralOp X hX (iteratedDeriv k f) a s * B k) u) +
                ((s⁻¹ : ℂ) ^ n) • Rem' u := by
  obtain ⟨C, hC0, hC⟩ := commutator_expansion_selfAdjoint hn hf hf_bdd hf_int
  refine ⟨C, hC0, fun {E} _ _ _ {A X} hA hX hX1 hTA {B} hB a {s} hs ↦ ?_⟩
  obtain ⟨Rem, hRem_le, hRem_eq⟩ := hC hA hX hX1 hTA hB a hs
  let S : E →L[ℂ] E :=
    (∑ k ∈ Finset.Ico 1 n,
      ((-1 : ℂ) ^ (k - 1) * (s⁻¹ : ℂ) ^ k / (Nat.factorial k : ℂ)) •
        (B k * rescaledSpectralOp X hX (iteratedDeriv k f) a s)) +
      ((s⁻¹ : ℂ) ^ n) • Rem
  have hS_skew : S = -S.adjoint := by
    have hdn := hA.dense_domain
    have heq_on : ∀ u ∈ (A.domain : Set E), S u = (-S.adjoint) u := fun u hu ↦ by
      refine hdn.eq_of_inner_right ℂ fun v hv ↦ ?_
      have hw_u := rescaledSpectralOp_mem_domain_of_isSelfAdjoint hn hf hf_bdd hf_int
        hA hX hX1 ((hasBoundedIteratedCommutators_iff A X n B).mp hB).1 hTA a hs u hu
      have hw_v := rescaledSpectralOp_mem_domain_of_isSelfAdjoint hn hf hf_bdd hf_int
        hA hX hX1 ((hasBoundedIteratedCommutators_iff A X n B).mp hB).1 hTA a hs v hv
      have hu_eq : A ⟨rescaledSpectralOp X hX f a s u, hw_u⟩ -
          rescaledSpectralOp X hX f a s (A ⟨u, hu⟩) = S u := by
        simpa [S, _root_.add_apply, sum_apply, _root_.smul_apply] using hRem_eq u hu
      have hv_eq : A ⟨rescaledSpectralOp X hX f a s v, hw_v⟩ -
          rescaledSpectralOp X hX f a s (A ⟨v, hv⟩) = S v := by
        simpa [S, _root_.add_apply, sum_apply, _root_.smul_apply] using hRem_eq v hv
      have hf_adj : (rescaledSpectralOp X hX f a s).adjoint = rescaledSpectralOp X hX f a s :=
        (ContinuousLinearMap.star_eq_adjoint _).symm.trans
          (isSelfAdjoint_rescaledSpectralOp X hX f a s)
      have hfa1 : ⟪v, rescaledSpectralOp X hX f a s (A ⟨u, hu⟩)⟫_ℂ =
          ⟪rescaledSpectralOp X hX f a s v, A ⟨u, hu⟩⟫_ℂ := by
        rw [← ContinuousLinearMap.adjoint_inner_right, hf_adj]
      have hfa2 : ⟪rescaledSpectralOp X hX f a s (A ⟨v, hv⟩), u⟫_ℂ =
          ⟪A ⟨v, hv⟩, rescaledSpectralOp X hX f a s u⟫_ℂ := by
        rw [← ContinuousLinearMap.adjoint_inner_left, hf_adj]
      rw [← hu_eq, _root_.neg_apply, inner_neg_right, ContinuousLinearMap.adjoint_inner_right,
        ← hv_eq, inner_sub_right, inner_sub_left, hfa1, hfa2,
        ← hA.isFormalAdjoint ⟨v, hv⟩ ⟨_, hw_u⟩, hA.isFormalAdjoint ⟨_, hw_v⟩ ⟨u, hu⟩]
      ring
    exact ContinuousLinearMap.ext fun u ↦
      congrFun (Continuous.ext_on hdn S.continuous (-S.adjoint).continuous heq_on) u
  refine ⟨-Rem.adjoint,
    (norm_neg _).trans_le ((ContinuousLinearMap.adjoint.norm_map Rem).le.trans hRem_le),
    fun u hu ↦ ?_⟩
  have hw_u := rescaledSpectralOp_mem_domain_of_isSelfAdjoint hn hf hf_bdd hf_int
    hA hX hX1 ((hasBoundedIteratedCommutators_iff A X n B).mp hB).1 hTA a hs u hu
  have hu_S : A ⟨rescaledSpectralOp X hX f a s u, hw_u⟩ -
      rescaledSpectralOp X hX f a s (A ⟨u, hu⟩) = S u := by
    simpa [S, _root_.add_apply, sum_apply, _root_.smul_apply] using hRem_eq u hu
  rw [hu_S, hS_skew]
  have hS_adj : -S.adjoint =
      (∑ k ∈ Finset.Ico 1 n,
        ((s⁻¹ : ℂ) ^ k / (Nat.factorial k : ℂ)) •
          (rescaledSpectralOp X hX (iteratedDeriv k f) a s * B k)) +
        ((s⁻¹ : ℂ) ^ n) • (-Rem.adjoint) := by
    dsimp only [S]
    rw [← ContinuousLinearMap.star_eq_adjoint, star_add, star_sum, neg_add,
      ← Finset.sum_neg_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
      have hkn : k ≤ n := (Finset.mem_Ico.mp hk).2.le
      have hBk_adj := adjoint_iteratedCommutator_of_isSelfAdjoint hA hX hX1 hTA hB hk1 hkn
      have hfk_sa : star (rescaledSpectralOp X hX (iteratedDeriv k f) a s) =
          rescaledSpectralOp X hX (iteratedDeriv k f) a s :=
        isSelfAdjoint_rescaledSpectralOp X hX (iteratedDeriv k f) a s
      rw [star_smul, star_mul, hfk_sa, ContinuousLinearMap.star_eq_adjoint, hBk_adj,
        mul_smul_comm, smul_smul, star_hsTerm_coeff k hk1 s, neg_smul, neg_neg]
    · rw [star_smul, ContinuousLinearMap.star_eq_adjoint, smul_neg, star_inv_pow]
  rw [hS_adj]
  simp only [_root_.add_apply, sum_apply, _root_.smul_apply]

/-- **Left-ordered Helffer–Sjöstrand commutator expansion for bounded operators `W`**:
`W * f((X - a) / s) - f((X - a) / s) * W` equals
`∑_{k=1}^{n-1} (-1)^{k-1} s^{-k} / k! (B_k f^{(k)}((X - a) / s)) + s^{-n} Rem`, with
`‖Rem‖ ≤ C * ‖B n‖` where `C ≥ 0` depends only on `n` and `f` (no semiboundedness assumption on
`X` required). -/
theorem commutator_expansion_clm {n : ℕ} (hn : 1 ≤ n)
    {f : ℝ → ℝ} (hf : ContDiff ℝ (n + 2) f)
    (hf_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℝ, |f x| ≤ M)
    (hf_int : ∀ k ∈ Finset.range (n + 3),
      Integrable (fun x : ℝ ↦
        HelfferSjostrand.japScalar x ^ ((k : ℤ) - 2) * |iteratedDeriv k f x|)) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
        {W : E →L[ℂ] E} {X : E →ₗ.[ℂ] E} (hX : IsSelfAdjoint X)
        {B : ℕ → (E →L[ℂ] E)}, HasBoundedIteratedCommutators ((W : E →ₗ[ℂ] E).toPMap ⊤) X n B →
        ∀ (a : ℝ) {s : ℝ}, 0 < s →
        ∃ Rem : E →L[ℂ] E,
          ‖Rem‖ ≤ C * ‖B n‖ ∧
          W * rescaledSpectralOp X hX f a s - rescaledSpectralOp X hX f a s * W =
            (∑ k ∈ Finset.Ico 1 n,
              ((-1 : ℂ) ^ (k - 1) * (s⁻¹ : ℂ) ^ k / (Nat.factorial k : ℂ)) •
                (B k * rescaledSpectralOp X hX (iteratedDeriv k f) a s)) +
              ((s⁻¹ : ℂ) ^ n) • Rem := by
  refine ⟨commutatorRemainderConst n f, commutatorRemainderConst_nonneg n f,
    fun {E} _ _ _ {W X} hX {B} hB a {s} hs ↦ ?_⟩
  refine ⟨commutatorRemainderOp X hX n (fun t : ℝ ↦ (f t : ℂ)) (B n) a s,
    norm_commutatorRemainderOp_le hn hX hf hf_int (B n) a hs, ?_⟩
  have hcompact : ∀ (g : ℝ → ℝ), ContDiff ℝ (n + 2) g → HasCompactSupport g →
      W * rescaledSpectralOp X hX g a s - rescaledSpectralOp X hX g a s * W =
        commutatorExpansionRHS X hX n B g a s := by
    intro g hg hsupp
    set gC : ℝ → ℂ := fun t ↦ (g t : ℂ)
    have hgC : ContDiff ℝ (n + 2) gC := Complex.ofRealCLM.contDiff.comp hg
    have hsuppC : HasCompactSupport gC := hsupp.comp_left Complex.ofReal_zero
    have h0_le : 0 + 1 ≤ n + 1 := Nat.add_le_add_right (Nat.zero_le n) 1
    have hhs0 := helfferSjostrand_rescaledSpectralOp_of_hasCompactSupport (k := 0) h0_le hX hg
      hsupp a hs
    simp only [Nat.factorial_zero, Nat.cast_one, inv_one, iteratedDeriv_zero, one_smul] at hhs0
    have hint0 := integrable_dbarWeighted_smul_rescaledResolvent_pow_local hX hgC
      (integrable_norm_dbarWeightedAlmostAnalyticExt_mul_inv_pow_of_hasCompactSupport
        h0_le hgC hsuppC) a hs
    let commCLM : (E →L[ℂ] E) →L[ℂ] (E →L[ℂ] E) :=
      ContinuousLinearMap.mul ℂ (E →L[ℂ] E) W - (ContinuousLinearMap.mul ℂ (E →L[ℂ] E)).flip W
    change commCLM (rescaledSpectralOp X hX g a s) = commutatorExpansionRHS X hX n B g a s
    rw [← hhs0, commCLM.map_smul, ← commCLM.integral_comp_comm hint0,
      ← integral_iterated_commutator_kernel hX B hg hsupp a hs]
    congr 1; refine integral_congr_ae (ae_snd_ne_zero.mono fun q hq ↦ ?_); dsimp only
    set z : ℂ := (q.1 : ℂ) + Complex.I * (q.2 : ℂ)
    have hz : z.im ≠ 0 := by simpa [z] using hq
    have hR_dom : ∀ v ∈ ((W : E →ₗ[ℂ] E).toPMap ⊤).domain,
        rescaledResolvent X hX a s z v ∈ ((W : E →ₗ[ℂ] E).toPMap ⊤).domain :=
      fun _ _ ↦ Submodule.mem_top
    have hR_comm : ∀ (v : E) (hv : v ∈ ((W : E →ₗ[ℂ] E).toPMap ⊤).domain),
        ((W : E →ₗ[ℂ] E).toPMap ⊤) ⟨rescaledResolvent X hX a s z v, hR_dom v hv⟩ -
          rescaledResolvent X hX a s z (((W : E →ₗ[ℂ] E).toPMap ⊤) ⟨v, hv⟩) =
        (s⁻¹ : ℂ) •
          (rescaledResolvent X hX a s z * B 1 * rescaledResolvent X hX a s z) v := fun v _ ↦
      congrArg (· v) (commutator_rescaledResolvent_clm hX
        ((hasBoundedIteratedCommutators_iff ((W : E →ₗ[ℂ] E).toPMap ⊤) X n B).mp hB).1 a hs hz)
    have hiter_op : W * rescaledResolvent X hX a s z - rescaledResolvent X hX a s z * W =
        (∑ k ∈ Finset.Ico 1 n,
          ((-1 : ℂ) ^ (k - 1) * (s⁻¹ : ℂ) ^ k) •
            (B k * rescaledResolvent X hX a s z ^ (k + 1))) +
          ((-1 : ℂ) ^ (n - 1) * (s⁻¹ : ℂ) ^ n) •
            (rescaledResolvent X hX a s z * B n * rescaledResolvent X hX a s z ^ n) := by
      ext v
      have hv := iterated_commutator_rescaledResolvent hX hB a hs hz hR_dom hR_comm
        hn le_rfl v Submodule.mem_top
      rw [_root_.add_apply, sum_apply]
      simp_rw [_root_.smul_apply]
      exact hv
    rw [commCLM.map_smul, pow_one]
    change HelfferSjostrand.dbarWeightedAlmostAnalyticExt (n + 1) gC q.1 q.2 •
        (W * rescaledResolvent X hX a s z - rescaledResolvent X hX a s z * W) = _
    rw [hiter_op, smul_add, Finset.smul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [smul_comm, mul_smul_comm]
    · rw [smul_comm]
  let fN : ℕ → ℝ → ℝ := fun N t ↦ f t * HelfferSjostrand.hsCutoff (t / ((N : ℝ) + 1))
  have h0_cd : ContDiff ℝ (0 : ℕ) f := hf.of_le (by positivity)
  have h0_bdd : ∀ j ≤ 0, ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℝ, |iteratedDeriv j f x| ≤ M := by
    intro j hj
    obtain rfl := Nat.eq_zero_of_le_zero hj
    simpa only [iteratedDeriv_zero] using hf_bdd
  ext u
  have hconv_u : Tendsto (fun N : ℕ ↦ rescaledSpectralOp X hX (fN N) a s u)
      atTop (𝓝 (rescaledSpectralOp X hX f a s u)) := by
    simpa only [iteratedDeriv_zero] using
      tendsto_rescaledSpectralOp_hsCutoff_apply hX h0_cd h0_bdd a hs u
  have hconv_Wu : Tendsto (fun N : ℕ ↦ rescaledSpectralOp X hX (fN N) a s (W u))
      atTop (𝓝 (rescaledSpectralOp X hX f a s (W u))) := by
    simpa only [iteratedDeriv_zero] using
      tendsto_rescaledSpectralOp_hsCutoff_apply hX h0_cd h0_bdd a hs (W u)
  have hL : Tendsto
      (fun N : ℕ ↦
        (W * rescaledSpectralOp X hX (fN N) a s - rescaledSpectralOp X hX (fN N) a s * W) u)
      atTop
      (𝓝 ((W * rescaledSpectralOp X hX f a s - rescaledSpectralOp X hX f a s * W) u)) := by
    simp only [_root_.sub_apply, mul_apply_eq_comp]
    exact ((W.continuous.tendsto _).comp hconv_u).sub hconv_Wu
  have hR := tendsto_commutatorExpansionRHS_apply hn hX B hf hf_bdd hf_int a hs u
  have heqN : ∀ N : ℕ,
      (W * rescaledSpectralOp X hX (fN N) a s - rescaledSpectralOp X hX (fN N) a s * W) u =
      commutatorExpansionRHS X hX n B (fN N) a s u := fun N ↦
    congrArg (· u) (hcompact (fN N)
      (hsCutoff_approx_cd_and_supp hf N).1 (hsCutoff_approx_cd_and_supp hf N).2)
  simp_rw [heqN] at hL
  exact tendsto_nhds_unique hL hR

/-- **Right-ordered Helffer–Sjöstrand commutator expansion for `[f((X - a) / s), W]`**:
`f((X - a) / s) * W - W * f((X - a) / s)` equals
`-(∑_{k=1}^{n-1} (s^{-k} / k!) (f^{(k)}((X - a) / s) B_k)) + s^{-n} Rem'`, with
`‖Rem'‖ ≤ C * ‖B n‖` where `C ≥ 0` depends only on `n` and `f`. -/
theorem commutator_expansion_clm_right {n : ℕ} (hn : 1 ≤ n)
    {f : ℝ → ℝ} (hf : ContDiff ℝ (n + 2) f)
    (hf_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℝ, |f x| ≤ M)
    (hf_int : ∀ k ∈ Finset.range (n + 3),
      Integrable (fun x : ℝ ↦
        HelfferSjostrand.japScalar x ^ ((k : ℤ) - 2) * |iteratedDeriv k f x|)) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
        {W : E →L[ℂ] E} {X : E →ₗ.[ℂ] E} (hX : IsSelfAdjoint X)
        {B : ℕ → (E →L[ℂ] E)}, HasBoundedIteratedCommutators ((W : E →ₗ[ℂ] E).toPMap ⊤) X n B →
        ∀ (a : ℝ) {s : ℝ}, 0 < s →
        ∃ Rem' : E →L[ℂ] E,
          ‖Rem'‖ ≤ C * ‖B n‖ ∧
          rescaledSpectralOp X hX f a s * W - W * rescaledSpectralOp X hX f a s =
            -(∑ k ∈ Finset.Ico 1 n,
              ((s⁻¹ : ℂ) ^ k / (Nat.factorial k : ℂ)) •
                (rescaledSpectralOp X hX (iteratedDeriv k f) a s * B k)) +
              ((s⁻¹ : ℂ) ^ n) • Rem' := by
  obtain ⟨C, hC0, hC⟩ := commutator_expansion_clm hn hf hf_bdd hf_int
  refine ⟨C, hC0, fun {E} _ _ _ {W X} hX {B} hB a {s} hs ↦ ?_⟩
  obtain ⟨Rem₀, hRem₀_le, hRem₀_eq⟩ := hC hX hB.adjoint_clm a hs
  have hnorm_adj : ‖(-1 : ℂ) ^ n • (B n).adjoint‖ = ‖B n‖ := by
    rw [norm_smul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      ContinuousLinearMap.adjoint.norm_map]
  rw [hnorm_adj] at hRem₀_le
  refine ⟨Rem₀.adjoint, (ContinuousLinearMap.adjoint.norm_map Rem₀).le.trans hRem₀_le, ?_⟩
  have hstar_lhs :
      star (W.adjoint * rescaledSpectralOp X hX f a s -
          rescaledSpectralOp X hX f a s * W.adjoint) =
        rescaledSpectralOp X hX f a s * W - W * rescaledSpectralOp X hX f a s := by
    have hf_sa : star (rescaledSpectralOp X hX f a s) = rescaledSpectralOp X hX f a s :=
      isSelfAdjoint_rescaledSpectralOp X hX f a s
    rw [star_sub, star_mul, star_mul, hf_sa, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_adjoint]
  rw [← hstar_lhs, hRem₀_eq, star_add, star_sum]
  congr 1
  · rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
    have hfk_sa : star (rescaledSpectralOp X hX (iteratedDeriv k f) a s) =
        rescaledSpectralOp X hX (iteratedDeriv k f) a s :=
      isSelfAdjoint_rescaledSpectralOp X hX (iteratedDeriv k f) a s
    rw [smul_mul_assoc, star_smul, star_smul, star_mul, hfk_sa,
      ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_adjoint, smul_smul,
      star_neg_one_pow, star_hsTerm_coeff k hk1 s, neg_smul]
  · rw [star_smul, ContinuousLinearMap.star_eq_adjoint, star_inv_pow]

end CommutatorExpansion

end LinearPMap

namespace HelfferSjostrand

open LinearPMap

private def iteratedBoundedComm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (W X₀ : E →L[ℂ] E) : ℕ → (E →L[ℂ] E)
  | 0 => W
  | k + 1 => iteratedBoundedComm W X₀ k * X₀ - X₀ * iteratedBoundedComm W X₀ k

private lemma hasBoundedIteratedCommutators_of_clm {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (W X₀ : E →L[ℂ] E) (hX₀ : IsSelfAdjoint X₀)
    (n : ℕ) :
    HasBoundedIteratedCommutators ((W : E →ₗ[ℂ] E).toPMap ⊤) ((X₀ : E →ₗ[ℂ] E).toPMap ⊤) n
      (iteratedBoundedComm W X₀) := by
  have hstep : ∀ M : E →L[ℂ] E,
      IsFormCommutator ((M : E →ₗ[ℂ] E).toPMap ⊤) ((X₀ : E →ₗ[ℂ] E).toPMap ⊤)
        (M * X₀ - X₀ * M) := fun M ↦ by
    rw [isFormCommutator_toPMap_top_iff]
    intro u v _ _
    have hX_adj : X₀.adjoint = X₀ := (ContinuousLinearMap.star_eq_adjoint X₀).symm.trans hX₀
    change ⟪u, (M * X₀ - X₀ * M) v⟫_ℂ = ⟪M.adjoint u, X₀ v⟫_ℂ - ⟪X₀ u, M v⟫_ℂ
    rw [ContinuousLinearMap.adjoint_inner_left M]
    have hX_inner : ⟪u, X₀ (M v)⟫_ℂ = ⟪X₀ u, M v⟫_ℂ := by
      rw [← ContinuousLinearMap.adjoint_inner_right X₀, hX_adj]
    rw [← hX_inner]
    change ⟪u, M (X₀ v) - X₀ (M v)⟫_ℂ = ⟪u, M (X₀ v)⟫_ℂ - ⟪u, X₀ (M v)⟫_ℂ
    rw [inner_sub_right]
  exact (hasBoundedIteratedCommutators_iff ((W : E →ₗ[ℂ] E).toPMap ⊤) ((X₀ : E →ₗ[ℂ] E).toPMap ⊤)
    n (iteratedBoundedComm W X₀)).mpr
    ⟨hstep W, fun k _ _ ↦ hstep (iteratedBoundedComm W X₀ k)⟩

/-- Non-vacuity witness on `WithLp 2 (ℂ × ℂ)` demonstrating joint satisfiability of all hypotheses
of `LinearPMap.commutator_expansion_selfAdjoint` with non-commuting self-adjoint operators
(`B 1 ≠ 0` and `B 2 ≠ 0`) and a smooth compactly supported symbol `f`. -/
theorem commutator_expansion_pauli_witness :
    ∃ (A X : WithLp 2 (ℂ × ℂ) →ₗ.[ℂ] WithLp 2 (ℂ × ℂ))
      (hX : IsSelfAdjoint X)
      (hX1 : ∀ u : X.domain,
        ‖(u : WithLp 2 (ℂ × ℂ))‖ ^ 2 ≤ RCLike.re ⟪(u : WithLp 2 (ℂ × ℂ)), X u⟫_ℂ)
      (B : ℕ → (WithLp 2 (ℂ × ℂ) →L[ℂ] WithLp 2 (ℂ × ℂ)))
      (f : ℝ → ℝ),
      IsSelfAdjoint A ∧
      (∀ u ∈ A.domain, lowerSemiboundedOneInv X hX hX1 u ∈ A.domain) ∧
      ContDiff ℝ 4 f ∧ HasCompactSupport f ∧
      HasBoundedIteratedCommutators A X 2 B ∧
      B 1 ≠ 0 ∧ B 2 ≠ 0 ∧
      ∃ C : ℝ, 0 ≤ C ∧
        ∀ (a : ℝ) {s : ℝ}, 0 < s →
          ∃ Rem : WithLp 2 (ℂ × ℂ) →L[ℂ] WithLp 2 (ℂ × ℂ),
            ‖Rem‖ ≤ C * ‖B 2‖ ∧
            ∀ (u : WithLp 2 (ℂ × ℂ)) (hu : u ∈ A.domain),
              ∃ hw : rescaledSpectralOp X hX f a s u ∈ A.domain,
                A ⟨rescaledSpectralOp X hX f a s u, hw⟩ -
                  rescaledSpectralOp X hX f a s (A ⟨u, hu⟩) =
                  (∑ k ∈ Finset.Ico 1 2,
                    ((-1 : ℂ) ^ (k - 1) * (s⁻¹ : ℂ) ^ k / (Nat.factorial k : ℂ)) •
                      (B k * rescaledSpectralOp X hX (iteratedDeriv k f) a s) u) +
                    ((s⁻¹ : ℂ) ^ 2) • Rem u := by
  let H := WithLp 2 (ℂ × ℂ)
  let A₀_lin : H →ₗ[ℂ] H :=
    { toFun := fun u ↦ WithLp.toLp 2 (u.ofLp.2, u.ofLp.1)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let A₀ : H →L[ℂ] H := A₀_lin.mkContinuous 1 fun u ↦ by
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [mul_pow, one_pow, one_mul, WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
    exact (add_comm _ _).le
  let X₀_lin : H →ₗ[ℂ] H :=
    { toFun := fun u ↦ WithLp.toLp 2 (u.ofLp.1, (2 : ℂ) * u.ofLp.2)
      map_add' := fun u v ↦ by rw [← WithLp.toLp_add]; congr 1; ext <;> simp [mul_add]
      map_smul' := fun c u ↦ by rw [← WithLp.toLp_smul]; congr 1; ext <;> simp [mul_left_comm] }
  let X₀ : H →L[ℂ] H := X₀_lin.mkContinuous 2 fun u ↦ by
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [mul_pow, WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
    have h1 : ‖(X₀_lin u).fst‖ = ‖u.fst‖ := rfl
    have h2 : ‖(X₀_lin u).snd‖ = 2 * ‖u.snd‖ := by
      change ‖(2 : ℂ) * u.ofLp.2‖ = 2 * ‖u.ofLp.2‖; rw [norm_mul, Complex.norm_ofNat]
    rw [h1, h2]; nlinarith [sq_nonneg ‖u.fst‖]
  have hA₀_sa : IsSelfAdjoint A₀ := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]; intro u v
    rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply]
    change ⟪u.ofLp.2, v.ofLp.1⟫_ℂ + ⟪u.ofLp.1, v.ofLp.2⟫_ℂ =
      ⟪u.ofLp.1, v.ofLp.2⟫_ℂ + ⟪u.ofLp.2, v.ofLp.1⟫_ℂ
    exact add_comm _ _
  have hX₀_sa : IsSelfAdjoint X₀ := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]; intro u v
    rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply]
    change ⟪u.ofLp.1, v.ofLp.1⟫_ℂ + ⟪(2 : ℂ) * u.ofLp.2, v.ofLp.2⟫_ℂ =
      ⟪u.ofLp.1, v.ofLp.1⟫_ℂ + ⟪u.ofLp.2, (2 : ℂ) * v.ofLp.2⟫_ℂ
    congr 1; rw [RCLike.inner_apply, RCLike.inner_apply, map_mul, Complex.conj_ofNat]; ring
  let A := (A₀ : H →ₗ[ℂ] H).toPMap ⊤
  let X := (X₀ : H →ₗ[ℂ] H).toPMap ⊤
  have hA : IsSelfAdjoint A := LinearPMap.isSelfAdjoint_toPMap_top hA₀_sa
  have hX : IsSelfAdjoint X := LinearPMap.isSelfAdjoint_toPMap_top hX₀_sa
  have hX1 : ∀ u : X.domain, ‖(u : H)‖ ^ 2 ≤ RCLike.re ⟪(u : H), X u⟫_ℂ := fun ⟨u, _⟩ ↦ by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    change ‖u.ofLp.1‖ ^ 2 + ‖u.ofLp.2‖ ^ 2 ≤ RCLike.re ⟪u, X₀ u⟫_ℂ
    rw [WithLp.prod_inner_apply]
    change ‖u.ofLp.1‖ ^ 2 + ‖u.ofLp.2‖ ^ 2 ≤
      RCLike.re (⟪u.ofLp.1, u.ofLp.1⟫_ℂ + ⟪u.ofLp.2, (2 : ℂ) • u.ofLp.2⟫_ℂ)
    rw [RCLike.re_to_complex, Complex.add_re, ← RCLike.re_to_complex, ← norm_sq_eq_re_inner,
      inner_smul_right, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero,
      ← RCLike.re_to_complex, ← norm_sq_eq_re_inner]
    nlinarith [sq_nonneg ‖u.ofLp.2‖]
  have hTA : ∀ u ∈ A.domain, lowerSemiboundedOneInv X hX hX1 u ∈ A.domain :=
    fun _ _ ↦ Submodule.mem_top
  let B := iteratedBoundedComm A₀ X₀
  have hB : HasBoundedIteratedCommutators A X 2 B :=
    hasBoundedIteratedCommutators_of_clm A₀ X₀ hX₀_sa 2
  let e₁ : H := WithLp.toLp 2 ((1 : ℂ), (0 : ℂ))
  let e₂ : H := WithLp.toLp 2 ((0 : ℂ), (1 : ℂ))
  have he2_ne : e₂ ≠ 0 := fun h0 ↦ one_ne_zero (congrArg (fun u : H ↦ u.ofLp.2) h0)
  have hB1_e1 : B 1 e₁ = (-1 : ℂ) • e₂ := by
    change A₀ (X₀ e₁) - X₀ (A₀ e₁) = (-1 : ℂ) • e₂
    have h1 : A₀ (X₀ e₁) = e₂ := by
      apply WithLp.ofLp_injective; change ((1 : ℂ), (2 : ℂ) * 0).swap = (0, 1); ext <;> norm_num
    have h2 : X₀ (A₀ e₁) = (2 : ℂ) • e₂ := by
      apply WithLp.ofLp_injective
      change ((0 : ℂ), (2 : ℂ) * 1) = (2 : ℂ) • ((0 : ℂ), (1 : ℂ)); ext <;> norm_num
    rw [h1, h2]; module
  have hB2_e1 : B 2 e₁ = e₂ := by
    change (B 1) (X₀ e₁) - X₀ (B 1 e₁) = e₂
    have hXe1 : X₀ e₁ = e₁ := by
      apply WithLp.ofLp_injective; change ((1 : ℂ), (2 : ℂ) * 0) = (1, 0); ext <;> norm_num
    have hXe2 : X₀ e₂ = (2 : ℂ) • e₂ := by
      apply WithLp.ofLp_injective
      change ((0 : ℂ), (2 : ℂ) * 1) = (2 : ℂ) • ((0 : ℂ), (1 : ℂ)); ext <;> norm_num
    rw [hXe1, hB1_e1, ContinuousLinearMap.map_smul, hXe2]; module
  have hB1_ne : B 1 ≠ 0 := fun h0 ↦ he2_ne (by simpa [h0, neg_one_smul] using hB1_e1.symm)
  have hB2_ne : B 2 ≠ 0 := fun h0 ↦ he2_ne (by simpa [h0] using hB2_e1.symm)
  have hf_cd : ContDiff ℝ 4 hsCutoff :=
    hsCutoff_contDiff.of_le (WithTop.coe_le_coe.mpr le_top)
  have hf_hyp := hasCompactSupport_bdd_and_integrable_japScalar (n := 2) hf_cd
    hasCompactSupport_hsCutoff
  obtain ⟨C, hC0, hC⟩ := commutator_expansion_selfAdjoint (n := 2) (by decide) hf_cd
    hf_hyp.1 hf_hyp.2
  refine ⟨A, X, hX, hX1, B, hsCutoff, hA, hTA, hf_cd, hasCompactSupport_hsCutoff,
    hB, hB1_ne, hB2_ne, C, hC0, fun a {s} hs ↦ ?_⟩
  obtain ⟨Rem, hRem_le, hRem_eq⟩ := hC hA hX hX1 hTA hB a hs
  exact ⟨Rem, hRem_le, fun u hu ↦ ⟨_, hRem_eq u hu⟩⟩

end HelfferSjostrand
