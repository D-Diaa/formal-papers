module

public import PaperLib.Analysis.Convolution.HolderMollifier

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.Analysis.Calculus.ContDiff.Convolution
import TauCeti.Topology.MetricSpace.Holder

/-!
# Higher-Order Mollifier Blowup, Symmetric Approximation, and Quadratic Commutators

Higher-order iterated Fréchet derivative blowup rates for Haar-rescaled radial mollification,
symmetric/even mollifier approximation errors including the $C^{1,\gamma}$ super-linear rate
$O(\ell^{1 + \gamma})$, and the Conti–De Lellis–Székelyhidi quadratic commutator estimate on
finite-dimensional real inner product spaces (`MeasureTheory`).

## Main declarations

* `MeasureTheory.mollifierDerivConst`, `MeasureTheory.mollifierDerivConst_nonneg`,
  `MeasureTheory.mollifierDerivConst_pos`: $L^1$ norm constants
  $C_m(\varphi) = \int_E \|D^m \varphi(y)\|\,\mathrm{d}y$ of all orders $m \in \mathbb{N}$ and
  strict positivity on nontrivial spaces when $\varphi(0) \neq 0$.
* `MeasureTheory.iteratedFDeriv_convolution_rescaledMollifier_eq_integral`,
  `MeasureTheory.iteratedFDeriv_radialMollification_eq_integral`,
  `MeasureTheory.norm_iteratedFDeriv_convolution_rescaledMollifier_le`,
  `MeasureTheory.norm_iteratedFDeriv_radialMollification_le`,
  `MeasureTheory.norm_iteratedFDeriv_radialMollification_le_of_forall_abs_le`: integral
  representation and local/global $O(\ell^{-m})$ higher-derivative blowup bounds for
  mollifications.
* `MeasureTheory.integral_id_smul_rescaledMollifier_eq_zero`,
  `MeasureTheory.integral_clm_smul_rescaledMollifier_eq_zero`: vanishing first moment of even
  rescaled mollifiers.
* `MeasureTheory.norm_convolution_rescaledMollifier_sub_le_of_holderOnWith`,
  `MeasureTheory.norm_convolution_rescaledMollifier_sub_le_of_norm_fderiv_le`,
  `MeasureTheory.norm_convolution_rescaledMollifier_sub_le_of_holderOnWith_fderiv`,
  `MeasureTheory.norm_convolution_rescaledMollifier_sub_le_of_norm_iteratedFDeriv_two_le`,
  `MeasureTheory.abs_radialMollification_sub_le_of_norm_fderiv_le`,
  `MeasureTheory.abs_radialMollification_sub_le_of_holderOnWith_fderiv`,
  `MeasureTheory.abs_radialMollification_sub_le_of_norm_iteratedFDeriv_two_le`,
  `MeasureTheory.abs_radialMollification_sub_le_min`: $O(\ell^\beta)$, $O(\ell)$,
  $O(\ell^{1+\gamma})$ ($C^{1,\gamma}$), and $O(\ell^2)$ mollifier approximation bounds for even
  kernels.
* `MeasureTheory.convolutionCommutator`, `MeasureTheory.mollifierCommutator`,
  `MeasureTheory.mollifierCommutatorConst`,
  `MeasureTheory.convolutionCommutator_sub_const`, `MeasureTheory.mollifierCommutator_sub_const`,
  `MeasureTheory.contDiff_mollifierCommutator`,
  `MeasureTheory.hasCompactSupport_mollifierCommutator`,
  `MeasureTheory.norm_iteratedFDeriv_convolutionCommutator_le`,
  `MeasureTheory.norm_iteratedFDeriv_mollifierCommutator_le`,
  `MeasureTheory.mollifierCommutator_self_nonneg`, `MeasureTheory.mollifierCommutator_const_left`,
  `MeasureTheory.exists_mollifierCommutator_pos`: bilinear and scalar quadratic mollifier
  commutators, shift invariance, $O(\ell^{2-m} M_1 M_2)$ Conti–De Lellis–Székelyhidi estimates,
  and non-vacuity witnesses.
-/

public section
noncomputable section

namespace MeasureTheory

open Set Filter Metric Topology ContinuousLinearMap
open scoped ContDiff NNReal ENNReal Convolution

/-! ### Section 1: Higher-order derivative $L^1$ constants and $O(\ell^{-m})$ blowup -/

section SupportHelper

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Helper converting `tsupport φ ⊆ closedBall 0 1` for continuous `φ` to vanishing outside
`ball 0 1`. -/
theorem eq_zero_of_one_le_norm_of_tsupport_subset_closedBall {φ : E → ℝ} (hφ_cont : Continuous φ)
    (hφ_tsupp : tsupport φ ⊆ Metric.closedBall 0 1) {w : E} (hw : 1 ≤ ‖w‖) : φ w = 0 := by
  by_contra hne
  have hw_mem : w ∈ Metric.closedBall (0 : E) 1 := hφ_tsupp (subset_tsupport φ hne)
  rw [Metric.mem_closedBall, dist_zero_right] at hw_mem
  have hnorm : ‖w‖ = 1 := le_antisymm hw_mem hw
  obtain ⟨r, hr, hball⟩ := Metric.continuousAt_iff.mp hφ_cont.continuousAt |φ w| (abs_pos.mpr hne)
  let z : E := (1 + r / 2) • w
  have hz_ball : z ∈ Metric.ball w r := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hz_sub : z - w = (r / 2) • w := by simp [z, add_smul]
    rw [hz_sub, norm_smul, Real.norm_of_nonneg (by positivity), hnorm, mul_one]
    linarith
  have hz_ne : φ z ≠ 0 := by
    have hlt := hball hz_ball
    rw [Real.dist_eq] at hlt
    intro hz0; rw [hz0, zero_sub, abs_neg] at hlt; exact lt_irrefl _ hlt
  have hz_mem : z ∈ Metric.closedBall (0 : E) 1 := hφ_tsupp (subset_tsupport φ hz_ne)
  rw [Metric.mem_closedBall, dist_zero_right] at hz_mem
  have hz_norm : ‖z‖ = 1 + r / 2 := by
    simp [z, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ 1 + r / 2), hnorm]
  linarith

end SupportHelper

section HigherDerivBlowup

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {φ : E → ℝ} {l : ℝ}

/-- Higher-order derivative $L^1$ constant
$C_m(\varphi) = \int_E \|D^m\varphi(w)\|\,\mathrm{d}w$. -/
def mollifierDerivConst (φ : E → ℝ) (m : ℕ) : ℝ := ∫ w : E, ‖iteratedFDeriv ℝ m φ w‖

/-- Definitional formula for `MeasureTheory.mollifierDerivConst`. -/
theorem mollifierDerivConst_def (φ : E → ℝ) :
    mollifierDerivConst φ = fun m ↦ ∫ w : E, ‖iteratedFDeriv ℝ m φ w‖ := by rfl

/-- Pointwise evaluation of `MeasureTheory.mollifierDerivConst`. -/
theorem mollifierDerivConst_apply (φ : E → ℝ) (m : ℕ) :
    mollifierDerivConst φ m = ∫ w : E, ‖iteratedFDeriv ℝ m φ w‖ := by rfl

/-- Nonnegativity $C_m(\varphi) \ge 0$ of `MeasureTheory.mollifierDerivConst`. -/
theorem mollifierDerivConst_nonneg (φ : E → ℝ) (m : ℕ) : 0 ≤ mollifierDerivConst φ m :=
  integral_nonneg fun _ ↦ norm_nonneg _

/-- Order-$0$ formula $C_0(\varphi) = \int_E |\varphi(w)|\,\mathrm{d}w$. -/
theorem mollifierDerivConst_zero_eq (φ : E → ℝ) :
    mollifierDerivConst φ 0 = ∫ w : E, |φ w| := by
  simp [mollifierDerivConst_apply, norm_iteratedFDeriv_zero]

/-- Order-$0$ unit normalization $C_0(\varphi) = 1$ when $\varphi \ge 0$ and
$\int_E \varphi = 1$. -/
theorem mollifierDerivConst_zero_of_nonneg (hφ_nn : ∀ w, 0 ≤ φ w) (hφ_int : ∫ w, φ w = 1) :
    mollifierDerivConst φ 0 = 1 := by
  rw [mollifierDerivConst_zero_eq]
  simpa only [← hφ_int] using
    integral_congr_ae (Eventually.of_forall fun w ↦ abs_of_nonneg (hφ_nn w))

/-- Order-$1$ identification of `MeasureTheory.mollifierDerivConst` with
`MeasureTheory.mollifierFirstDerivConst`. -/
theorem mollifierDerivConst_one_eq (φ : E → ℝ) :
    mollifierDerivConst φ 1 = mollifierFirstDerivConst φ := by
  simp [mollifierDerivConst_apply, mollifierFirstDerivConst_def, norm_iteratedFDeriv_one]

/-- Order-$2$ identification of `MeasureTheory.mollifierDerivConst` with
`MeasureTheory.mollifierSecondDerivConst`. -/
theorem mollifierDerivConst_two_eq (φ : E → ℝ) :
    mollifierDerivConst φ 2 = mollifierSecondDerivConst φ := by
  simp [mollifierDerivConst_apply, mollifierSecondDerivConst_def]

/-- Strict positivity $C_m(\varphi) > 0$ on nontrivial $E$ for all $m \in \mathbb{N}$ when
$\varphi \in C^m(E)$ vanishes for $\|w\| \ge 1$ and $\varphi(0) \neq 0$. -/
theorem mollifierDerivConst_pos [Nontrivial E] {m : ℕ} (hφ_diff : ContDiff ℝ m φ)
    (hφ_supp : ∀ w : E, 1 ≤ ‖w‖ → φ w = 0) (hφ0 : φ 0 ≠ 0) :
    0 < mollifierDerivConst φ m := by
  have hex : ∀ k : ℕ, k ≤ m → ∃ y : E, iteratedFDeriv ℝ k φ y ≠ 0 := by
    intro k hk
    induction k with
    | zero =>
      refine ⟨0, fun h0 ↦ hφ0 ?_⟩
      simpa [norm_iteratedFDeriv_zero] using congrArg norm h0
    | succ k ih =>
      obtain ⟨y, hy⟩ := ih (Nat.le_of_succ_le hk)
      by_contra! hsucc
      have hdiff_k : Differentiable ℝ (iteratedFDeriv ℝ k φ) :=
        hφ_diff.differentiable_iteratedFDeriv (Nat.cast_lt.mpr (Nat.lt_of_succ_le hk))
      have hf0 : ∀ z : E, fderiv ℝ (iteratedFDeriv ℝ k φ) z = 0 := fun z ↦ by
        have hz : ‖iteratedFDeriv ℝ (k + 1) φ z‖ = 0 := by rw [hsucc z, norm_zero]
        rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply,
          LinearIsometryEquiv.norm_map, norm_eq_zero] at hz
        exact hz
      have hconst := is_const_of_fderiv_eq_zero hdiff_k hf0
      obtain ⟨e₂, he₂⟩ := exists_norm_eq (E := E) zero_le_two
      have hev_phi : φ =ᶠ[𝓝 e₂] 0 := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds
          (show 1 < ‖e₂‖ by linarith [he₂])] with z hz
        exact hφ_supp z hz.le
      have hev0 : iteratedFDeriv ℝ k φ =ᶠ[𝓝 e₂] 0 := by
        refine (hev_phi.iteratedFDeriv ℝ k).trans ?_
        filter_upwards with z; simp
      exact hy ((hconst y e₂).trans hev0.eq_of_nhds)
  obtain ⟨y, hy⟩ := hex m le_rfl
  rw [mollifierDerivConst_apply]
  have hcs_φ : HasCompactSupport φ :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 1) fun w hw ↦
      Metric.mem_closedBall.mpr (by
        rw [dist_zero_right]
        by_contra! hgt; exact hw (hφ_supp w hgt.le))
  exact Continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero
    (hφ_diff.continuous_iteratedFDeriv le_rfl).norm (hcs_φ.iteratedFDeriv m).norm
    (fun _ ↦ norm_nonneg _) (norm_ne_zero_iff.mpr hy)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma iteratedFDeriv_rescaledMollifier_eq {m : ℕ} (l : ℝ) (hφ : ContDiff ℝ m φ) (y : E) :
    iteratedFDeriv ℝ m (rescaledMollifier φ l) y =
      (l ^ (-(Module.finrank ℝ E : ℝ)) * (l⁻¹) ^ m) • iteratedFDeriv ℝ m φ (l⁻¹ • y) := by
  have h_eq : rescaledMollifier φ l =
      fun z ↦ l ^ (-(Module.finrank ℝ E : ℝ)) • φ (l⁻¹ • z) := by
    ext z; simp [smul_eq_mul]
  rw [h_eq, iteratedFDeriv_const_smul_apply' (f := fun z ↦ φ (l⁻¹ • z))
      (hφ.comp (contDiff_id.const_smul l⁻¹)).contDiffAt,
    iteratedFDeriv_comp_const_smul l⁻¹ hφ, smul_smul]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma iteratedFDeriv_rescaledMollifier_eq_zero_of_lt_norm {m : ℕ} (hl : 0 < l)
    (hφ_supp : ∀ w : E, 1 ≤ ‖w‖ → φ w = 0) {y : E} (hy : l < ‖y‖) :
    iteratedFDeriv ℝ m (rescaledMollifier φ l) y = 0 := by
  have hev : rescaledMollifier φ l =ᶠ[𝓝 y] 0 := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hy] with z hz
    exact rescaledMollifier_eq_zero_of_le_norm hl hφ_supp hz.le
  exact (hev.iteratedFDeriv ℝ m).eq_of_nhds.trans (by simp)

/-- Rescaled $L^1$ norm of $D^m \varphi_\ell$:
$\int_E \|D^m \varphi_\ell(y)\|\,\mathrm{d}y = C_m(\varphi)\,\ell^{-m}$ for $\ell > 0$. -/
theorem integral_norm_iteratedFDeriv_rescaledMollifier_eq {m : ℕ} (hl : 0 < l)
    (hφ : ContDiff ℝ m φ) :
    ∫ y : E, ‖iteratedFDeriv ℝ m (rescaledMollifier φ l) y‖ =
      mollifierDerivConst φ m * l ^ (-(m : ℝ)) := by
  have h_pt : ∀ y : E, ‖iteratedFDeriv ℝ m (rescaledMollifier φ l) y‖ =
      (l ^ (-(Module.finrank ℝ E : ℝ)) * (l⁻¹) ^ m) * ‖iteratedFDeriv ℝ m φ (l⁻¹ • y)‖ :=
    fun y ↦ by
      rw [iteratedFDeriv_rescaledMollifier_eq l hφ y, norm_smul, Real.norm_of_nonneg
        (mul_nonneg (Real.rpow_nonneg hl.le _) (pow_nonneg (inv_nonneg.mpr hl.le) _))]
  simp_rw [h_pt]
  rw [integral_const_mul,
    Measure.integral_comp_smul_of_nonneg volume (fun y ↦ ‖iteratedFDeriv ℝ m φ y‖) l⁻¹
      (hR := inv_nonneg.mpr hl.le), smul_eq_mul, Real.rpow_neg hl.le, Real.rpow_natCast,
    mollifierDerivConst_apply, Real.rpow_neg hl.le, Real.rpow_natCast]
  simp only [inv_pow, inv_inv]
  have hne : l ^ Module.finrank ℝ E ≠ 0 := pow_ne_zero (Module.finrank ℝ E) hl.ne'
  calc ((l ^ Module.finrank ℝ E)⁻¹ * (l ^ m)⁻¹) *
        (l ^ Module.finrank ℝ E * ∫ y, ‖iteratedFDeriv ℝ m φ y‖)
      = ((l ^ Module.finrank ℝ E)⁻¹ * l ^ Module.finrank ℝ E) *
          ((∫ y, ‖iteratedFDeriv ℝ m φ y‖) * (l ^ m)⁻¹) := by ring
    _ = (∫ y, ‖iteratedFDeriv ℝ m φ y‖) * (l ^ m)⁻¹ := by rw [inv_mul_cancel₀ hne, one_mul]

/-- Integrability of $y \mapsto \|D^m \varphi_\ell(y)\|$ on $E$ when $\ell > 0$,
$\varphi \in C^m(E)$, and $\varphi$ vanishes for $\|w\| \ge 1$. -/
theorem integrable_norm_iteratedFDeriv_rescaledMollifier {m : ℕ} (hl : 0 < l)
    (hφ_supp : ∀ w : E, 1 ≤ ‖w‖ → φ w = 0) (hφ_diff : ContDiff ℝ m φ) :
    Integrable (fun y : E ↦ ‖iteratedFDeriv ℝ m (rescaledMollifier φ l) y‖) volume :=
  ((contDiff_rescaledMollifier l hφ_diff).continuous_iteratedFDeriv
    le_rfl).norm.integrable_of_hasCompactSupport
    ((hasCompactSupport_rescaledMollifier hl hφ_supp).iteratedFDeriv m).norm

section BanachValued

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F}

/-- $C^n$ smoothness of the vector-valued convolution $\varphi_\ell \star f$ for
$f \in L^1_{\mathrm{loc}}(E; F)$ and $\varphi \in C^n(E)$ vanishing outside $B_1(0)$. -/
theorem contDiff_convolution_rescaledMollifier {n : ℕ∞} (hl : 0 < l)
    (hφ_supp : ∀ w : E, 1 ≤ ‖w‖ → φ w = 0) (hφ_diff : ContDiff ℝ n φ)
    (hf : LocallyIntegrable f volume) :
    ContDiff ℝ n (rescaledMollifier φ l ⋆[lsmul ℝ ℝ, volume] f) :=
  (hasCompactSupport_rescaledMollifier hl hφ_supp).contDiff_convolution_left (lsmul ℝ ℝ)
    (contDiff_rescaledMollifier l hφ_diff) hf

/-- Iterated Fréchet derivative representation for vector-valued mollifications:
$D^m(\varphi_\ell \star f)(x) = \int_E (D^m\varphi_\ell(y)) \cdot f(x - y)\,\mathrm{d}y$
evaluated via `ContinuousMultilinearMap.smulRight`. -/
theorem iteratedFDeriv_convolution_rescaledMollifier_eq_integral {m : ℕ}
    (hl : 0 < l) (hφ_supp : ∀ w : E, 1 ≤ ‖w‖ → φ w = 0) (hφ_diff : ContDiff ℝ m φ)
    (hf : LocallyIntegrable f volume) (x : E) :
    iteratedFDeriv ℝ m (rescaledMollifier φ l ⋆[lsmul ℝ ℝ, volume] f) x =
      ∫ y : E, (iteratedFDeriv ℝ m (rescaledMollifier φ l) y).smulRight (f (x - y)) := by
  have hflip : (rescaledMollifier φ l ⋆[lsmul ℝ ℝ, volume] f) =
      f ⋆[(lsmul ℝ ℝ : ℝ →L[ℝ] F →L[ℝ] F).flip, volume] rescaledMollifier φ l := by
    rw [convolution_flip]
  rw [hflip, (hasCompactSupport_rescaledMollifier hl hφ_supp).iteratedFDeriv_convolution_right
    (lsmul ℝ ℝ).flip hf (contDiff_rescaledMollifier l hφ_diff) le_rfl,
    convolution_def, ← integral_sub_left_eq_self _ volume x]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  ext v
  simp [ContinuousLinearMap.compContinuousMultilinearMapL_apply]

/-- Local higher-order derivative blowup estimate for vector-valued mollifications:
if $\|f(y)\| \le M$ on $\overline{B_\ell(x)}$, then
$\|D^m(\varphi_\ell \star f)(x)\| \le C_m(\varphi)\,M\,\ell^{-m}$. -/
theorem norm_iteratedFDeriv_convolution_rescaledMollifier_le {m : ℕ} {M : ℝ}
    {x : E} (hl : 0 < l) (hφ_supp : ∀ w : E, 1 ≤ ‖w‖ → φ w = 0) (hφ_diff : ContDiff ℝ m φ)
    (hf_loc : LocallyIntegrable f volume) (hf_bnd : ∀ y ∈ Metric.closedBall x l, ‖f y‖ ≤ M) :
    ‖iteratedFDeriv ℝ m (rescaledMollifier φ l ⋆[lsmul ℝ ℝ, volume] f) x‖ ≤
      mollifierDerivConst φ m * M * l ^ (-(m : ℝ)) := by
  rw [iteratedFDeriv_convolution_rescaledMollifier_eq_integral hl hφ_supp hφ_diff hf_loc x]
  have hint := integrable_norm_iteratedFDeriv_rescaledMollifier hl hφ_supp hφ_diff
  have hM : 0 ≤ M := (norm_nonneg (f x)).trans (hf_bnd x (Metric.mem_closedBall_self hl.le))
  refine (norm_integral_le_of_norm_le (hint.mul_const M)
    (Eventually.of_forall fun y ↦ ?_)).trans_eq ?_
  · by_cases hy : ‖y‖ ≤ l
    · have hmem : x - y ∈ Metric.closedBall x l := by
        simpa [Metric.mem_closedBall, dist_eq_norm] using hy
      rw [ContinuousMultilinearMap.norm_smulRight]
      exact mul_le_mul_of_nonneg_left (hf_bnd (x - y) hmem) (norm_nonneg _)
    · push Not at hy
      rw [iteratedFDeriv_rescaledMollifier_eq_zero_of_lt_norm hl hφ_supp hy,
        ContinuousMultilinearMap.norm_smulRight, norm_zero, zero_mul]
      exact mul_nonneg le_rfl hM
  · rw [integral_mul_const, integral_norm_iteratedFDeriv_rescaledMollifier_eq hl hφ_diff]
    ring

/-- Global higher-order derivative blowup estimate for vector-valued mollifications when
$\|f(y)\| \le M$ everywhere on $E$. -/
theorem norm_iteratedFDeriv_convolution_rescaledMollifier_le_of_forall_norm_le
    {m : ℕ} {M : ℝ} (hl : 0 < l) (hφ_supp : ∀ w : E, 1 ≤ ‖w‖ → φ w = 0)
    (hφ_diff : ContDiff ℝ m φ) (hf_loc : LocallyIntegrable f volume)
    (hf_bnd : ∀ y : E, ‖f y‖ ≤ M) (x : E) :
    ‖iteratedFDeriv ℝ m (rescaledMollifier φ l ⋆[lsmul ℝ ℝ, volume] f) x‖ ≤
      mollifierDerivConst φ m * M * l ^ (-(m : ℝ)) :=
  norm_iteratedFDeriv_convolution_rescaledMollifier_le hl hφ_supp hφ_diff hf_loc
    (fun y _ ↦ hf_bnd y)

end BanachValued

section RealValued

variable {f : E → ℝ} {M : ℝ} {x : E}

/-- Iterated Fréchet derivative representation for scalar radial mollifications:
$D^m(f^\ell)(x) = \int_E f(x - y)\,D^m\varphi_\ell(y)\,\mathrm{d}y$. -/
theorem iteratedFDeriv_radialMollification_eq_integral {m : ℕ} (hl : 0 < l)
    (hφ_supp : ∀ w : E, 1 ≤ ‖w‖ → φ w = 0) (hφ_diff : ContDiff ℝ m φ)
    (hf : LocallyIntegrable f volume) (x : E) :
    iteratedFDeriv ℝ m (radialMollification φ l f) x =
      ∫ y : E, f (x - y) • iteratedFDeriv ℝ m (rescaledMollifier φ l) y := by
  rw [radialMollification_eq_convolution,
    iteratedFDeriv_convolution_rescaledMollifier_eq_integral hl hφ_supp hφ_diff hf x]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  ext v; simp [mul_comm]

/-- Local higher-order derivative blowup estimate for scalar radial mollifications:
if $|f(y)| \le M$ on $\overline{B_\ell(x)}$, then
$\|D^m(f^\ell)(x)\| \le C_m(\varphi)\,M\,\ell^{-m}$. -/
theorem norm_iteratedFDeriv_radialMollification_le {m : ℕ} (hl : 0 < l)
    (hφ_supp : ∀ w : E, 1 ≤ ‖w‖ → φ w = 0) (hφ_diff : ContDiff ℝ m φ)
    (hf_loc : LocallyIntegrable f volume) (hf_bnd : ∀ y ∈ Metric.closedBall x l, |f y| ≤ M) :
    ‖iteratedFDeriv ℝ m (radialMollification φ l f) x‖ ≤
      mollifierDerivConst φ m * M * l ^ (-(m : ℝ)) := by
  rw [radialMollification_eq_convolution]
  exact norm_iteratedFDeriv_convolution_rescaledMollifier_le hl hφ_supp hφ_diff hf_loc
    (fun y hy ↦ by simpa only [Real.norm_eq_abs] using hf_bnd y hy)

/-- Global higher-order derivative blowup estimate for scalar radial mollifications when
$|f(y)| \le M$ everywhere on $E$. -/
theorem norm_iteratedFDeriv_radialMollification_le_of_forall_abs_le {m : ℕ} (hl : 0 < l)
    (hφ_supp : ∀ w : E, 1 ≤ ‖w‖ → φ w = 0) (hφ_diff : ContDiff ℝ m φ)
    (hf_loc : LocallyIntegrable f volume) (hf_bnd : ∀ y : E, |f y| ≤ M) (x : E) :
    ‖iteratedFDeriv ℝ m (radialMollification φ l f) x‖ ≤
      mollifierDerivConst φ m * M * l ^ (-(m : ℝ)) :=
  norm_iteratedFDeriv_radialMollification_le hl hφ_supp hφ_diff hf_loc (fun y _ ↦ hf_bnd y)

end RealValued

end HigherDerivBlowup

/-! ### Section 2: Symmetric/even mollifier approximation errors including $C^{1,\gamma}$ -/

section EvenApproximation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {φ : E → ℝ} {l : ℝ}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Evenness of `MeasureTheory.rescaledMollifier` when $\varphi(-w) = \varphi(w)$. -/
theorem rescaledMollifier_neg (hφ_even : ∀ w : E, φ (-w) = φ w) (l : ℝ) (y : E) :
    rescaledMollifier φ l (-y) = rescaledMollifier φ l y := by
  simp only [rescaledMollifier_apply, smul_neg, hφ_even]

/-- Vanishing first moment $\int_E \varphi_\ell(y)\,y\,\mathrm{d}y = 0$ for an even kernel
$\varphi$. -/
theorem integral_id_smul_rescaledMollifier_eq_zero (hφ_even : ∀ w : E, φ (-w) = φ w) (l : ℝ) :
    ∫ y : E, rescaledMollifier φ l y • y = 0 := by
  have hneg : ∫ y : E, rescaledMollifier φ l (-y) • (-y) =
      ∫ y : E, rescaledMollifier φ l y • y :=
    integral_neg_eq_self (fun y ↦ rescaledMollifier φ l y • y) volume
  have hflip : ∫ y : E, rescaledMollifier φ l (-y) • (-y) =
      - ∫ y : E, rescaledMollifier φ l y • y := by
    simp_rw [rescaledMollifier_neg hφ_even, smul_neg, integral_neg]
  have h2 : (2 : ℝ) • ∫ y : E, rescaledMollifier φ l y • y = 0 := by
    rw [two_smul]
    conv_lhs => rhs; rw [← hneg, hflip]
    exact add_neg_cancel _
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

/-- Vanishing linear-map first moment $\int_E \varphi_\ell(y)\,L(y)\,\mathrm{d}y = 0$ for any
continuous linear map $L : E \to_{\mathbb{R}} F$ and even kernel $\varphi$. -/
theorem integral_clm_smul_rescaledMollifier_eq_zero {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (hφ_even : ∀ w : E, φ (-w) = φ w) (l : ℝ) (L : E →L[ℝ] F) :
    ∫ y : E, rescaledMollifier φ l y • L y = 0 := by
  have hneg : ∫ y : E, rescaledMollifier φ l (-y) • L (-y) =
      ∫ y : E, rescaledMollifier φ l y • L y :=
    integral_neg_eq_self (fun y ↦ rescaledMollifier φ l y • L y) volume
  have hflip : ∫ y : E, rescaledMollifier φ l (-y) • L (-y) =
      - ∫ y : E, rescaledMollifier φ l y • L y := by
    simp_rw [rescaledMollifier_neg hφ_even, map_neg, smul_neg, integral_neg]
  have h2 : (2 : ℝ) • ∫ y : E, rescaledMollifier φ l y • L y = 0 := by
    rw [two_smul]
    conv_lhs => rhs; rw [← hneg, hflip]
    exact add_neg_cancel _
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

private lemma integrable_rescaledMollifier_of_integral_eq_one (hl : 0 < l)
    (hφ_int : ∫ w : E, φ w = 1) : Integrable (rescaledMollifier φ l) volume :=
  integrable_of_integral_eq_one ((integral_rescaledMollifier hl).trans hφ_int)

private lemma integrable_rescaledMollifier_smul_clm {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (hl : 0 < l) (hφ_supp : ∀ w : E, 1 ≤ ‖w‖ → φ w = 0)
    (hφ_int : ∫ w : E, φ w = 1) (L : E →L[ℝ] F) :
    Integrable (fun y : E ↦ rescaledMollifier φ l y • L y) volume := by
  have hφ_int' := integrable_rescaledMollifier_of_integral_eq_one hl hφ_int
  refine (hφ_int'.norm.mul_const (‖L‖ * l)).mono' ?_ (Eventually.of_forall fun y ↦ ?_)
  · exact hφ_int'.aestronglyMeasurable.smul L.continuous.aestronglyMeasurable
  · by_cases hy : ‖y‖ ≤ l
    · rw [norm_smul]
      exact mul_le_mul_of_nonneg_left ((L.le_opNorm y).trans
        (mul_le_mul_of_nonneg_left hy (norm_nonneg L))) (norm_nonneg _)
    · push Not at hy
      rw [rescaledMollifier_eq_zero_of_le_norm hl hφ_supp hy.le, zero_smul, norm_zero]
      exact mul_nonneg (norm_nonneg _) (mul_nonneg (norm_nonneg L) hl.le)

section BanachApprox

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {f : E → F} {x : E} {κ β γ : ℝ≥0} {M₁ M₂ : ℝ}

private lemma norm_convolution_rescaledMollifier_sub_le_of_local_bound (hl : 0 < l)
    (hφ_nn : ∀ w, 0 ≤ φ w) (hφ_supp : ∀ w : E, 1 ≤ ‖w‖ → φ w = 0) (hφ_int : ∫ w : E, φ w = 1)
    (hf_cont : ContinuousOn f (Metric.closedBall x l)) {B : ℝ} (hB : 0 ≤ B)
    (hf_est : ∀ y : E, ‖y‖ ≤ l → ‖f (x - y) - f x‖ ≤ B) :
    ‖(rescaledMollifier φ l ⋆[lsmul ℝ ℝ, volume] f) x - f x‖ ≤ B := by
  have hφ_i := integrable_rescaledMollifier_of_integral_eq_one hl hφ_int
  have h_ball : ∀ y : E, ‖y‖ ≤ l → x - y ∈ Metric.closedBall x l := fun y hy ↦ by
    simpa [Metric.mem_closedBall, dist_eq_norm] using hy
  have hint_f : Integrable (fun y : E ↦ rescaledMollifier φ l y • f (x - y)) volume := by
    have h_meas : AEStronglyMeasurable
        (fun y ↦ rescaledMollifier φ l y • ((Metric.closedBall x l).indicator f) (x - y))
        volume :=
      hφ_i.aestronglyMeasurable.smul
        (((aestronglyMeasurable_indicator_iff Metric.isClosed_closedBall.measurableSet).mpr
          (hf_cont.aestronglyMeasurable
            Metric.isClosed_closedBall.measurableSet)).comp_quasiMeasurePreserving
          (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving)
    refine (hφ_i.norm.mul_const (‖f x‖ + B)).mono' ?_ (Eventually.of_forall fun y ↦ ?_)
    · refine h_meas.congr (Eventually.of_forall fun y ↦ ?_)
      dsimp only
      by_cases hy : ‖y‖ ≤ l
      · rw [Set.indicator_of_mem (h_ball y hy)]
      · push Not at hy
        rw [rescaledMollifier_eq_zero_of_le_norm hl hφ_supp hy.le, zero_smul, zero_smul]
    · by_cases hy : ‖y‖ ≤ l
      · rw [norm_smul]
        have hfy : ‖f (x - y)‖ ≤ ‖f x‖ + B := by
          calc ‖f (x - y)‖ = ‖(f (x - y) - f x) + f x‖ := by simp
            _ ≤ ‖f (x - y) - f x‖ + ‖f x‖ := norm_add_le _ _
            _ ≤ B + ‖f x‖ := add_le_add (hf_est y hy) le_rfl
            _ = ‖f x‖ + B := add_comm _ _
        exact mul_le_mul_of_nonneg_left hfy (norm_nonneg _)
      · push Not at hy
        rw [rescaledMollifier_eq_zero_of_le_norm hl hφ_supp hy.le, zero_smul, norm_zero]
        exact mul_nonneg (norm_nonneg _) (add_nonneg (norm_nonneg _) hB)
  have h_eq : (rescaledMollifier φ l ⋆[lsmul ℝ ℝ, volume] f) x - f x =
      ∫ y : E, rescaledMollifier φ l y • (f (x - y) - f x) := by
    have h_c : ∫ y : E, rescaledMollifier φ l y • f x = f x := by
      rw [integral_smul_const, (integral_rescaledMollifier hl).trans hφ_int, one_smul]
    conv_lhs => rw [convolution_def, ← h_c]
    simp_rw [lsmul_apply]
    rw [← integral_sub hint_f (hφ_i.smul_const (f x))]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    dsimp only; rw [smul_sub]
  rw [h_eq]
  refine (norm_integral_le_of_norm_le (hφ_i.mul_const B)
    (Eventually.of_forall fun y ↦ ?_)).trans_eq ?_
  · by_cases hy : ‖y‖ ≤ l
    · rw [norm_smul, Real.norm_of_nonneg (rescaledMollifier_nonneg hl.le hφ_nn y)]
      exact mul_le_mul_of_nonneg_left (hf_est y hy) (rescaledMollifier_nonneg hl.le hφ_nn y)
    · push Not at hy
      rw [rescaledMollifier_eq_zero_of_le_norm hl hφ_supp hy.le, zero_smul, norm_zero, zero_mul]
  · rw [integral_mul_const, (integral_rescaledMollifier hl).trans hφ_int, one_mul]

private lemma norm_convolution_rescaledMollifier_sub_le_of_even_taylor (hl : 0 < l)
    (hφ_nn : ∀ w, 0 ≤ φ w) (hφ_supp : ∀ w : E, 1 ≤ ‖w‖ → φ w = 0) (hφ_int : ∫ w : E, φ w = 1)
    (hφ_even : ∀ w : E, φ (-w) = φ w) (hf_cont : ContinuousOn f (Metric.closedBall x l))
    (L : E →L[ℝ] F) {B : ℝ} (hB : 0 ≤ B)
    (hf_est : ∀ y : E, ‖y‖ ≤ l → ‖f (x - y) - f x - L (-y)‖ ≤ B) :
    ‖(rescaledMollifier φ l ⋆[lsmul ℝ ℝ, volume] f) x - f x‖ ≤ B := by
  have hφ_i := integrable_rescaledMollifier_of_integral_eq_one hl hφ_int
  have h_ball : ∀ y : E, ‖y‖ ≤ l → x - y ∈ Metric.closedBall x l := fun y hy ↦ by
    simpa [Metric.mem_closedBall, dist_eq_norm] using hy
  have hint_f : Integrable (fun y : E ↦ rescaledMollifier φ l y • f (x - y)) volume := by
    have h_meas : AEStronglyMeasurable
        (fun y ↦ rescaledMollifier φ l y • ((Metric.closedBall x l).indicator f) (x - y))
        volume :=
      hφ_i.aestronglyMeasurable.smul
        (((aestronglyMeasurable_indicator_iff Metric.isClosed_closedBall.measurableSet).mpr
          (hf_cont.aestronglyMeasurable
            Metric.isClosed_closedBall.measurableSet)).comp_quasiMeasurePreserving
          (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving)
    refine (hφ_i.norm.mul_const (‖f x‖ + ‖L‖ * l + B)).mono' ?_
      (Eventually.of_forall fun y ↦ ?_)
    · refine h_meas.congr (Eventually.of_forall fun y ↦ ?_)
      dsimp only
      by_cases hy : ‖y‖ ≤ l
      · rw [Set.indicator_of_mem (h_ball y hy)]
      · push Not at hy
        rw [rescaledMollifier_eq_zero_of_le_norm hl hφ_supp hy.le, zero_smul, zero_smul]
    · by_cases hy : ‖y‖ ≤ l
      · rw [norm_smul]
        have hL_y : ‖L (-y)‖ ≤ ‖L‖ * l := by
          refine (L.le_opNorm (-y)).trans ?_
          rw [norm_neg]
          exact mul_le_mul_of_nonneg_left hy (norm_nonneg L)
        have hfy : ‖f (x - y)‖ ≤ ‖f x‖ + ‖L‖ * l + B := by
          calc ‖f (x - y)‖ = ‖(f (x - y) - f x - L (-y)) + (f x + L (-y))‖ := by
                congr 1; abel
            _ ≤ ‖f (x - y) - f x - L (-y)‖ + (‖f x‖ + ‖L (-y)‖) :=
                (norm_add_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))
            _ ≤ B + (‖f x‖ + ‖L‖ * l) := add_le_add (hf_est y hy) (add_le_add_right hL_y _)
            _ = ‖f x‖ + ‖L‖ * l + B := by ring
        exact mul_le_mul_of_nonneg_left hfy (norm_nonneg _)
      · push Not at hy
        rw [rescaledMollifier_eq_zero_of_le_norm hl hφ_supp hy.le, zero_smul, norm_zero]
        exact mul_nonneg (norm_nonneg _) (add_nonneg (add_nonneg (norm_nonneg _)
          (mul_nonneg (norm_nonneg L) hl.le)) hB)
  have hint_L : Integrable (fun y : E ↦ rescaledMollifier φ l y • L (-y)) volume := by
    have hL := (integrable_rescaledMollifier_smul_clm hl hφ_supp hφ_int L).neg
    exact hL.congr (Eventually.of_forall fun y ↦ by simp)
  have h_L0 : ∫ y : E, rescaledMollifier φ l y • L (-y) = 0 := by
    simp_rw [map_neg, smul_neg, integral_neg, integral_clm_smul_rescaledMollifier_eq_zero hφ_even,
      neg_zero]
  have h_eq : (rescaledMollifier φ l ⋆[lsmul ℝ ℝ, volume] f) x - f x =
      ∫ y : E, rescaledMollifier φ l y • (f (x - y) - f x - L (-y)) := by
    have h_c : ∫ y : E, rescaledMollifier φ l y • f x = f x := by
      rw [integral_smul_const, (integral_rescaledMollifier hl).trans hφ_int, one_smul]
    conv_lhs => rw [convolution_def, ← h_c]
    simp_rw [lsmul_apply]
    have hint_sub : Integrable (fun y : E ↦ rescaledMollifier φ l y • f (x - y) -
        rescaledMollifier φ l y • f x) volume := hint_f.sub (hφ_i.smul_const (f x))
    rw [← integral_sub hint_f (hφ_i.smul_const (f x)), ← sub_zero (∫ y, _), ← h_L0,
      ← integral_sub hint_sub hint_L]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    simp only [smul_sub]
  rw [h_eq]
  refine (norm_integral_le_of_norm_le (hφ_i.mul_const B)
    (Eventually.of_forall fun y ↦ ?_)).trans_eq ?_
  · by_cases hy : ‖y‖ ≤ l
    · rw [norm_smul, Real.norm_of_nonneg (rescaledMollifier_nonneg hl.le hφ_nn y)]
      exact mul_le_mul_of_nonneg_left (hf_est y hy) (rescaledMollifier_nonneg hl.le hφ_nn y)
    · push Not at hy
      rw [rescaledMollifier_eq_zero_of_le_norm hl hφ_supp hy.le, zero_smul, norm_zero, zero_mul]
  · rw [integral_mul_const, (integral_rescaledMollifier hl).trans hφ_int, one_mul]

/-- Quantitative $C^{0,\beta}$ mollification error $\|(\varphi_\ell \star f)(x) - f(x)\| \le
\kappa\,\ell^\beta$ for Banach-valued $f$ that is $(\kappa, \beta)$-Hölder on
$\overline{B_\ell(x)}$ ($\beta > 0$). -/
theorem norm_convolution_rescaledMollifier_sub_le_of_holderOnWith (hl : 0 < l) (hβ : 0 < β)
    (hφ_nn : ∀ w, 0 ≤ φ w) (hφ_supp : ∀ w : E, 1 ≤ ‖w‖ → φ w = 0) (hφ_int : ∫ w : E, φ w = 1)
    (hf : HolderOnWith κ β f (Metric.closedBall x l)) :
    ‖(rescaledMollifier φ l ⋆[lsmul ℝ ℝ, volume] f) x - f x‖ ≤ κ * l ^ (β : ℝ) := by
  refine norm_convolution_rescaledMollifier_sub_le_of_local_bound hl hφ_nn hφ_supp hφ_int
    (hf.continuousOn hβ) (mul_nonneg κ.coe_nonneg (Real.rpow_nonneg hl.le _)) fun y hy ↦ ?_
  have hmem : x - y ∈ Metric.closedBall x l := by
    simpa [Metric.mem_closedBall, dist_eq_norm] using hy
  have hd := hf.dist_le hmem (Metric.mem_closedBall_self hl.le)
  rw [dist_eq_norm, dist_eq_norm, sub_sub_cancel_left, norm_neg] at hd
  exact hd.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (norm_nonneg y) hy β.coe_nonneg) κ.coe_nonneg)

/-- Quantitative $C^1$ mollification error $\|(\varphi_\ell \star f)(x) - f(x)\| \le M_1 \ell$
for Banach-valued $f$ differentiable on $\overline{B_\ell(x)}$ with $\|Df(z)\| \le M_1$. -/
theorem norm_convolution_rescaledMollifier_sub_le_of_norm_fderiv_le (hl : 0 < l)
    (hφ_nn : ∀ w, 0 ≤ φ w) (hφ_supp : ∀ w : E, 1 ≤ ‖w‖ → φ w = 0) (hφ_int : ∫ w : E, φ w = 1)
    (hf_diff : ∀ z ∈ Metric.closedBall x l, DifferentiableAt ℝ f z)
    (hf_bnd : ∀ z ∈ Metric.closedBall x l, ‖fderiv ℝ f z‖ ≤ M₁) :
    ‖(rescaledMollifier φ l ⋆[lsmul ℝ ℝ, volume] f) x - f x‖ ≤ M₁ * l := by
  have hM₁ : 0 ≤ M₁ :=
    (norm_nonneg (fderiv ℝ f x)).trans (hf_bnd x (Metric.mem_closedBall_self hl.le))
  refine norm_convolution_rescaledMollifier_sub_le_of_local_bound hl hφ_nn hφ_supp hφ_int
    (fun z hz ↦ (hf_diff z hz).continuousAt.continuousWithinAt) (mul_nonneg hM₁ hl.le) fun y hy ↦ ?_
  have hmem : x - y ∈ Metric.closedBall x l := by
    simpa [Metric.mem_closedBall, dist_eq_norm] using hy
  have hmv := (convex_closedBall x l).norm_image_sub_le_of_norm_fderiv_le hf_diff hf_bnd
    (Metric.mem_closedBall_self hl.le) hmem
  rw [sub_sub_cancel_left, norm_neg] at hmv
  exact hmv.trans (mul_le_mul_of_nonneg_left hy hM₁)

/-- Quantitative $C^{1,\gamma}$ mollification error for even kernels:
if $\varphi$ is even, $f$ is differentiable on $\overline{B_\ell(x)}$, and $Df$ is
$(\kappa, \gamma)$-Hölder on $\overline{B_\ell(x)}$, then
$\|(\varphi_\ell \star f)(x) - f(x)\| \le \kappa\,\ell^{1 + \gamma}$. -/
theorem norm_convolution_rescaledMollifier_sub_le_of_holderOnWith_fderiv (hl : 0 < l)
    (hφ_nn : ∀ w, 0 ≤ φ w) (hφ_supp : ∀ w : E, 1 ≤ ‖w‖ → φ w = 0) (hφ_int : ∫ w : E, φ w = 1)
    (hφ_even : ∀ w : E, φ (-w) = φ w)
    (hf_diff : ∀ z ∈ Metric.closedBall x l, DifferentiableAt ℝ f z)
    (hf_holder : HolderOnWith κ γ (fderiv ℝ f) (Metric.closedBall x l)) :
    ‖(rescaledMollifier φ l ⋆[lsmul ℝ ℝ, volume] f) x - f x‖ ≤ κ * l ^ (1 + (γ : ℝ)) := by
  refine norm_convolution_rescaledMollifier_sub_le_of_even_taylor hl hφ_nn hφ_supp hφ_int hφ_even
    (fun z hz ↦ (hf_diff z hz).continuousAt.continuousWithinAt) (fderiv ℝ f x)
    (mul_nonneg κ.coe_nonneg (Real.rpow_nonneg hl.le _)) fun y hy ↦ ?_
  let g : E → F := fun z ↦ f z - fderiv ℝ f x (z - x)
  have hg_deriv : ∀ z ∈ Metric.closedBall x l,
      HasFDerivWithinAt g (fderiv ℝ f z - fderiv ℝ f x) (Metric.closedBall x l) z :=
    fun z hz ↦ ((hf_diff z hz).hasFDerivAt.sub
      ((fderiv ℝ f x).hasFDerivAt.comp z ((hasFDerivAt_id z).sub_const x))).hasFDerivWithinAt
  have hg_bnd : ∀ z ∈ Metric.closedBall x l,
      ‖fderiv ℝ f z - fderiv ℝ f x‖ ≤ κ * l ^ (γ : ℝ) := fun z hz ↦ by
    have hd := hf_holder.dist_le hz (Metric.mem_closedBall_self hl.le)
    rw [dist_eq_norm] at hd
    exact hd.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow dist_nonneg hz γ.coe_nonneg) κ.coe_nonneg)
  have hmem : x - y ∈ Metric.closedBall x l := by
    simpa [Metric.mem_closedBall, dist_eq_norm] using hy
  have hmv := (convex_closedBall x l).norm_image_sub_le_of_norm_hasFDerivWithin_le hg_deriv hg_bnd
    (Metric.mem_closedBall_self hl.le) hmem
  have h_eq : g (x - y) - g x = f (x - y) - f x - fderiv ℝ f x (-y) := by
    simp only [g, sub_self, map_zero, sub_zero, sub_sub_cancel_left]
    abel
  rw [h_eq, sub_sub_cancel_left, norm_neg] at hmv
  calc ‖f (x - y) - f x - fderiv ℝ f x (-y)‖
      ≤ κ * l ^ (γ : ℝ) * ‖y‖ := hmv
    _ ≤ κ * l ^ (γ : ℝ) * l :=
        mul_le_mul_of_nonneg_left hy (mul_nonneg κ.coe_nonneg (Real.rpow_nonneg hl.le _))
    _ = κ * l ^ (1 + (γ : ℝ)) := by
        rw [Real.rpow_add hl, Real.rpow_one]; ring

/-- Quantitative $C^2$ mollification error for even kernels:
if $\varphi$ is even and $f$ is twice differentiable on $\overline{B_\ell(x)}$ with
$\|D^2 f(z)\| \le M_2$, then $\|(\varphi_\ell \star f)(x) - f(x)\| \le M_2 \ell^2$. -/
theorem norm_convolution_rescaledMollifier_sub_le_of_norm_iteratedFDeriv_two_le (hl : 0 < l)
    (hφ_nn : ∀ w, 0 ≤ φ w) (hφ_supp : ∀ w : E, 1 ≤ ‖w‖ → φ w = 0) (hφ_int : ∫ w : E, φ w = 1)
    (hφ_even : ∀ w : E, φ (-w) = φ w)
    (hf_diff1 : ∀ z ∈ Metric.closedBall x l, DifferentiableAt ℝ f z)
    (hf_diff2 : ∀ z ∈ Metric.closedBall x l, DifferentiableAt ℝ (fderiv ℝ f) z)
    (hf_bnd2 : ∀ z ∈ Metric.closedBall x l, ‖iteratedFDeriv ℝ 2 f z‖ ≤ M₂) :
    ‖(rescaledMollifier φ l ⋆[lsmul ℝ ℝ, volume] f) x - f x‖ ≤ M₂ * l ^ 2 := by
  have hM₂ : 0 ≤ M₂ :=
    (norm_nonneg (iteratedFDeriv ℝ 2 f x)).trans (hf_bnd2 x (Metric.mem_closedBall_self hl.le))
  have hf_lip : HolderOnWith M₂.toNNReal 1 (fderiv ℝ f) (Metric.closedBall x l) := by
    refine HolderOnWith.of_dist_le fun z₁ hz₁ z₂ hz₂ ↦ ?_
    have h_bnd : ∀ z ∈ Metric.closedBall x l, ‖fderiv ℝ (fderiv ℝ f) z‖ ≤ M₂ := fun z hz ↦ by
      rw [← norm_iteratedFDeriv_zero (𝕜 := ℝ), norm_iteratedFDeriv_fderiv,
        norm_iteratedFDeriv_fderiv]
      exact hf_bnd2 z hz
    have hmv := (convex_closedBall x l).norm_image_sub_le_of_norm_fderiv_le hf_diff2 h_bnd hz₂ hz₁
    simpa [dist_eq_norm, Real.coe_toNNReal _ hM₂] using hmv
  have h := norm_convolution_rescaledMollifier_sub_le_of_holderOnWith_fderiv hl hφ_nn hφ_supp
    hφ_int hφ_even hf_diff1 hf_lip
  rw [Real.coe_toNNReal _ hM₂, NNReal.coe_one, show (1 : ℝ) + 1 = 2 by norm_num, Real.rpow_two] at h
  exact h

/-- Unified symmetric-mollifier approximation estimate for Banach-valued functions:
$\|(\varphi_\ell \star f)(x) - f(x)\| \le \min\{M_2 \ell^2,\, M_1 \ell,\, \kappa \ell^\beta\}$. -/
theorem norm_convolution_rescaledMollifier_sub_le_min (hl : 0 < l) (hβ : 0 < β)
    (hφ_nn : ∀ w, 0 ≤ φ w) (hφ_supp : ∀ w : E, 1 ≤ ‖w‖ → φ w = 0) (hφ_int : ∫ w : E, φ w = 1)
    (hφ_even : ∀ w : E, φ (-w) = φ w)
    (hf_diff1 : ∀ z ∈ Metric.closedBall x l, DifferentiableAt ℝ f z)
    (hf_diff2 : ∀ z ∈ Metric.closedBall x l, DifferentiableAt ℝ (fderiv ℝ f) z)
    (hf_holder0 : HolderOnWith κ β f (Metric.closedBall x l))
    (hf_bnd1 : ∀ z ∈ Metric.closedBall x l, ‖fderiv ℝ f z‖ ≤ M₁)
    (hf_bnd2 : ∀ z ∈ Metric.closedBall x l, ‖iteratedFDeriv ℝ 2 f z‖ ≤ M₂) :
    ‖(rescaledMollifier φ l ⋆[lsmul ℝ ℝ, volume] f) x - f x‖ ≤
      min (M₂ * l ^ 2) (min (M₁ * l) (κ * l ^ (β : ℝ))) :=
  le_min
    (norm_convolution_rescaledMollifier_sub_le_of_norm_iteratedFDeriv_two_le hl hφ_nn hφ_supp
      hφ_int hφ_even hf_diff1 hf_diff2 hf_bnd2)
    (le_min
      (norm_convolution_rescaledMollifier_sub_le_of_norm_fderiv_le hl hφ_nn hφ_supp hφ_int
        hf_diff1 hf_bnd1)
      (norm_convolution_rescaledMollifier_sub_le_of_holderOnWith hl hβ hφ_nn hφ_supp hφ_int
        hf_holder0))

end BanachApprox

section RealApprox

variable {f : E → ℝ} {x : E} {κ β γ : ℝ≥0} {M₁ M₂ : ℝ}

/-- Quantitative $C^1$ mollification error $|f^\ell(x) - f(x)| \le M_1 \ell$. -/
theorem abs_radialMollification_sub_le_of_norm_fderiv_le (hl : 0 < l) (hφ_nn : ∀ w, 0 ≤ φ w)
    (hφ_supp : ∀ w : E, 1 ≤ ‖w‖ → φ w = 0) (hφ_int : ∫ w : E, φ w = 1)
    (hf_diff : ∀ z ∈ Metric.closedBall x l, DifferentiableAt ℝ f z)
    (hf_bnd : ∀ z ∈ Metric.closedBall x l, ‖fderiv ℝ f z‖ ≤ M₁) :
    |radialMollification φ l f x - f x| ≤ M₁ * l := by
  rw [radialMollification_eq_convolution, ← Real.norm_eq_abs]
  exact norm_convolution_rescaledMollifier_sub_le_of_norm_fderiv_le hl hφ_nn hφ_supp hφ_int
    hf_diff hf_bnd

/-- Quantitative $C^{1,\gamma}$ mollification error for even kernels:
$|f^\ell(x) - f(x)| \le \kappa\,\ell^{1 + \gamma}$. -/
theorem abs_radialMollification_sub_le_of_holderOnWith_fderiv (hl : 0 < l)
    (hφ_nn : ∀ w, 0 ≤ φ w) (hφ_supp : ∀ w : E, 1 ≤ ‖w‖ → φ w = 0) (hφ_int : ∫ w : E, φ w = 1)
    (hφ_even : ∀ w : E, φ (-w) = φ w)
    (hf_diff : ∀ z ∈ Metric.closedBall x l, DifferentiableAt ℝ f z)
    (hf_holder : HolderOnWith κ γ (fderiv ℝ f) (Metric.closedBall x l)) :
    |radialMollification φ l f x - f x| ≤ κ * l ^ (1 + (γ : ℝ)) := by
  rw [radialMollification_eq_convolution, ← Real.norm_eq_abs]
  exact norm_convolution_rescaledMollifier_sub_le_of_holderOnWith_fderiv hl hφ_nn hφ_supp hφ_int
    hφ_even hf_diff hf_holder

/-- Quantitative $C^2$ mollification error for even kernels:
$|f^\ell(x) - f(x)| \le M_2 \ell^2$. -/
theorem abs_radialMollification_sub_le_of_norm_iteratedFDeriv_two_le (hl : 0 < l)
    (hφ_nn : ∀ w, 0 ≤ φ w) (hφ_supp : ∀ w : E, 1 ≤ ‖w‖ → φ w = 0) (hφ_int : ∫ w : E, φ w = 1)
    (hφ_even : ∀ w : E, φ (-w) = φ w)
    (hf_diff1 : ∀ z ∈ Metric.closedBall x l, DifferentiableAt ℝ f z)
    (hf_diff2 : ∀ z ∈ Metric.closedBall x l, DifferentiableAt ℝ (fderiv ℝ f) z)
    (hf_bnd2 : ∀ z ∈ Metric.closedBall x l, ‖iteratedFDeriv ℝ 2 f z‖ ≤ M₂) :
    |radialMollification φ l f x - f x| ≤ M₂ * l ^ 2 := by
  rw [radialMollification_eq_convolution, ← Real.norm_eq_abs]
  exact norm_convolution_rescaledMollifier_sub_le_of_norm_iteratedFDeriv_two_le hl hφ_nn hφ_supp
    hφ_int hφ_even hf_diff1 hf_diff2 hf_bnd2

/-- Unified symmetric-mollifier approximation estimate:
$|f^\ell(x) - f(x)| \le \min\{M_2 \ell^2,\, M_1 \ell,\, \kappa \ell^\beta\}$. -/
theorem abs_radialMollification_sub_le_min (hl : 0 < l) (hβ : 0 < β) (hφ_nn : ∀ w, 0 ≤ φ w)
    (hφ_supp : ∀ w : E, 1 ≤ ‖w‖ → φ w = 0) (hφ_int : ∫ w : E, φ w = 1)
    (hφ_even : ∀ w : E, φ (-w) = φ w)
    (hf_diff1 : ∀ z ∈ Metric.closedBall x l, DifferentiableAt ℝ f z)
    (hf_diff2 : ∀ z ∈ Metric.closedBall x l, DifferentiableAt ℝ (fderiv ℝ f) z)
    (hf_holder0 : HolderOnWith κ β f (Metric.closedBall x l))
    (hf_bnd1 : ∀ z ∈ Metric.closedBall x l, ‖fderiv ℝ f z‖ ≤ M₁)
    (hf_bnd2 : ∀ z ∈ Metric.closedBall x l, ‖iteratedFDeriv ℝ 2 f z‖ ≤ M₂) :
    |radialMollification φ l f x - f x| ≤
      min (M₂ * l ^ 2) (min (M₁ * l) (κ * l ^ (β : ℝ))) :=
  le_min
    (abs_radialMollification_sub_le_of_norm_iteratedFDeriv_two_le hl hφ_nn hφ_supp hφ_int hφ_even
      hf_diff1 hf_diff2 hf_bnd2)
    (le_min
      (abs_radialMollification_sub_le_of_norm_fderiv_le hl hφ_nn hφ_supp hφ_int hf_diff1 hf_bnd1)
      (abs_radialMollification_sub_le_of_holderOnWith hl hβ hφ_nn hφ_supp hφ_int hf_holder0))

end RealApprox

end EvenApproximation

/-! ### Section 3: Conti–De Lellis–Székelyhidi quadratic commutator estimate -/

section Commutator

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Bilinear mollifier commutator
$(B(f, g))_\ell(x) - B(f_\ell(x), g_\ell(x))$ for a continuous bilinear pairing
$B : F_1 \to_{\mathbb{R}} F_2 \to_{\mathbb{R}} F_3$. -/
def convolutionCommutator {F₁ F₂ F₃ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [NormedAddCommGroup F₃] [NormedSpace ℝ F₃]
    (φ : E → ℝ) (l : ℝ) (B : F₁ →L[ℝ] F₂ →L[ℝ] F₃) (f : E → F₁) (g : E → F₂) (x : E) : F₃ :=
  (rescaledMollifier φ l ⋆[lsmul ℝ ℝ, volume] (fun y ↦ B (f y) (g y))) x -
    B ((rescaledMollifier φ l ⋆[lsmul ℝ ℝ, volume] f) x)
      ((rescaledMollifier φ l ⋆[lsmul ℝ ℝ, volume] g) x)

/-- Definitional formula for `MeasureTheory.convolutionCommutator`. -/
theorem convolutionCommutator_def {F₁ F₂ F₃ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [NormedAddCommGroup F₃] [NormedSpace ℝ F₃]
    (φ : E → ℝ) (l : ℝ) (B : F₁ →L[ℝ] F₂ →L[ℝ] F₃) (f : E → F₁) (g : E → F₂) :
    convolutionCommutator φ l B f g = fun x ↦
      (rescaledMollifier φ l ⋆[lsmul ℝ ℝ, volume] (fun y ↦ B (f y) (g y))) x -
        B ((rescaledMollifier φ l ⋆[lsmul ℝ ℝ, volume] f) x)
          ((rescaledMollifier φ l ⋆[lsmul ℝ ℝ, volume] g) x) := by rfl

/-- Pointwise evaluation of `MeasureTheory.convolutionCommutator`. -/
@[simp, grind =]
theorem convolutionCommutator_apply {F₁ F₂ F₃ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [NormedAddCommGroup F₃] [NormedSpace ℝ F₃]
    (φ : E → ℝ) (l : ℝ) (B : F₁ →L[ℝ] F₂ →L[ℝ] F₃) (f : E → F₁) (g : E → F₂) (x : E) :
    convolutionCommutator φ l B f g x =
      (rescaledMollifier φ l ⋆[lsmul ℝ ℝ, volume] (fun y ↦ B (f y) (g y))) x -
        B ((rescaledMollifier φ l ⋆[lsmul ℝ ℝ, volume] f) x)
          ((rescaledMollifier φ l ⋆[lsmul ℝ ℝ, volume] g) x) := by rfl

/-- Scalar quadratic mollifier commutator $(fg)^\ell(x) - f^\ell(x)\,g^\ell(x)$. -/
def mollifierCommutator (φ : E → ℝ) (l : ℝ) (f g : E → ℝ) (x : E) : ℝ :=
  radialMollification φ l (fun y ↦ f y * g y) x -
    radialMollification φ l f x * radialMollification φ l g x

/-- Definitional formula for `MeasureTheory.mollifierCommutator`. -/
theorem mollifierCommutator_def (φ : E → ℝ) (l : ℝ) (f g : E → ℝ) :
    mollifierCommutator φ l f g = fun x ↦
      radialMollification φ l (fun y ↦ f y * g y) x -
        radialMollification φ l f x * radialMollification φ l g x := by rfl

/-- Pointwise evaluation of `MeasureTheory.mollifierCommutator`. -/
@[simp, grind =]
theorem mollifierCommutator_apply (φ : E → ℝ) (l : ℝ) (f g : E → ℝ) (x : E) :
    mollifierCommutator φ l f g x =
      radialMollification φ l (fun y ↦ f y * g y) x -
        radialMollification φ l f x * radialMollification φ l g x := by rfl

/-- Identification of `MeasureTheory.mollifierCommutator` with the bilinear commutator for
`ContinuousLinearMap.mul ℝ ℝ`. -/
theorem mollifierCommutator_eq_convolutionCommutator (φ : E → ℝ) (l : ℝ) (f g : E → ℝ) :
    mollifierCommutator φ l f g = convolutionCommutator φ l (ContinuousLinearMap.mul ℝ ℝ) f g := by
  ext x
  simp only [mollifierCommutator_apply, convolutionCommutator_apply,
    radialMollification_eq_convolution, ContinuousLinearMap.mul_apply']

/-- Explicit constant $C_{\mathrm{comm}}(\varphi, m) = C_m(\varphi) +
\sum_{i=0}^m \binom{m}{i} C_i(\varphi)\,C_{m-i}(\varphi)$ appearing in the
Conti–De Lellis–Székelyhidi commutator estimate. -/
def mollifierCommutatorConst (φ : E → ℝ) (m : ℕ) : ℝ :=
  mollifierDerivConst φ m +
    ∑ i ∈ Finset.range (m + 1),
      (m.choose i : ℝ) * mollifierDerivConst φ i * mollifierDerivConst φ (m - i)

/-- Definitional formula for `MeasureTheory.mollifierCommutatorConst`. -/
theorem mollifierCommutatorConst_def (φ : E → ℝ) :
    mollifierCommutatorConst φ = fun m ↦ mollifierDerivConst φ m +
      ∑ i ∈ Finset.range (m + 1),
        (m.choose i : ℝ) * mollifierDerivConst φ i * mollifierDerivConst φ (m - i) := by rfl

/-- Pointwise evaluation of `MeasureTheory.mollifierCommutatorConst`. -/
@[simp, grind =]
theorem mollifierCommutatorConst_apply (φ : E → ℝ) (m : ℕ) :
    mollifierCommutatorConst φ m = mollifierDerivConst φ m +
      ∑ i ∈ Finset.range (m + 1),
        (m.choose i : ℝ) * mollifierDerivConst φ i * mollifierDerivConst φ (m - i) := by rfl

/-- Nonnegativity $C_{\mathrm{comm}}(\varphi, m) \ge 0$. -/
theorem mollifierCommutatorConst_nonneg (φ : E → ℝ) (m : ℕ) : 0 ≤ mollifierCommutatorConst φ m :=
  add_nonneg (mollifierDerivConst_nonneg φ m)
    (Finset.sum_nonneg fun _ _ ↦ mul_nonneg
      (mul_nonneg (Nat.cast_nonneg _) (mollifierDerivConst_nonneg φ _))
      (mollifierDerivConst_nonneg φ _))

/-- Strict positivity $C_{\mathrm{comm}}(\varphi, m) > 0$ on nontrivial $E$ when
$\varphi \in C^m(E)$ vanishes for $\|w\| \ge 1$ and $\varphi(0) \neq 0$. -/
theorem mollifierCommutatorConst_pos [Nontrivial E] {φ : E → ℝ} {m : ℕ}
    (hφ_diff : ContDiff ℝ m φ) (hφ_supp : ∀ w : E, 1 ≤ ‖w‖ → φ w = 0) (hφ0 : φ 0 ≠ 0) :
    0 < mollifierCommutatorConst φ m :=
  add_pos_of_pos_of_nonneg (mollifierDerivConst_pos hφ_diff hφ_supp hφ0)
    (Finset.sum_nonneg fun _ _ ↦ mul_nonneg
      (mul_nonneg (Nat.cast_nonneg _) (mollifierDerivConst_nonneg φ _))
      (mollifierDerivConst_nonneg φ _))

section CommutatorProps

variable {φ : E → ℝ} {l : ℝ}

private lemma convolution_rescaledMollifier_const {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] (hl : 0 < l) (hφ_int : ∫ w : E, φ w = 1) (c : F)
    (x : E) :
    (rescaledMollifier φ l ⋆[lsmul ℝ ℝ, volume] fun _ : E ↦ c) x = c := by
  rw [convolution_def]
  simp_rw [lsmul_apply]
  rw [integral_smul_const, (integral_rescaledMollifier hl).trans hφ_int, one_smul]

private lemma convolution_lsmul_sub_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ρ : E → ℝ} {f₁ f₂ : E → F} {x : E}
    (h1 : ConvolutionExistsAt ρ f₁ x (lsmul ℝ ℝ) volume)
    (h2 : ConvolutionExistsAt ρ f₂ x (lsmul ℝ ℝ) volume) :
    (ρ ⋆[lsmul ℝ ℝ, volume] (f₁ - f₂)) x =
      (ρ ⋆[lsmul ℝ ℝ, volume] f₁) x - (ρ ⋆[lsmul ℝ ℝ, volume] f₂) x := by
  rw [convolution_def, convolution_def, convolution_def, ← integral_sub h1.integrable h2.integrable]
  refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
  simp only [Pi.sub_apply, lsmul_apply, smul_sub]

private lemma convolutionExistsAt_lsmul_sub {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ρ : E → ℝ} {f₁ f₂ : E → F} {x : E}
    (h1 : ConvolutionExistsAt ρ f₁ x (lsmul ℝ ℝ) volume)
    (h2 : ConvolutionExistsAt ρ f₂ x (lsmul ℝ ℝ) volume) :
    ConvolutionExistsAt ρ (f₁ - f₂) x (lsmul ℝ ℝ) volume :=
  (h1.integrable.sub h2.integrable).congr
    (Eventually.of_forall fun t ↦ by simp [lsmul_apply, smul_sub])

private lemma locallyIntegrable_clm_comp {F₁ F₂ : Type*} [NormedAddCommGroup F₁]
    [NormedSpace ℝ F₁] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] (L : F₁ →L[ℝ] F₂)
    {f : E → F₁} (hf : LocallyIntegrable f volume) :
    LocallyIntegrable (fun y ↦ L (f y)) volume :=
  locallyIntegrableOn_univ.mp (L.locallyIntegrableOn_comp (hf.locallyIntegrableOn univ))

/-- Shift invariance of `MeasureTheory.convolutionCommutator`: subtracting constants $c, d$ leaves
the bilinear commutator unchanged when $\int_E \varphi = 1$. -/
theorem convolutionCommutator_sub_const {F₁ F₂ F₃ : Type*} [NormedAddCommGroup F₁]
    [NormedSpace ℝ F₁] [CompleteSpace F₁] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
    [CompleteSpace F₂] [NormedAddCommGroup F₃] [NormedSpace ℝ F₃] [CompleteSpace F₃]
    (B : F₁ →L[ℝ] F₂ →L[ℝ] F₃) (hl : 0 < l) (hφ_cont : Continuous φ)
    (hφ_supp : ∀ w : E, 1 ≤ ‖w‖ → φ w = 0) (hφ_int : ∫ w : E, φ w = 1) {f : E → F₁}
    {g : E → F₂} (hf_loc : LocallyIntegrable f volume) (hg_loc : LocallyIntegrable g volume)
    (hfg_loc : LocallyIntegrable (fun y ↦ B (f y) (g y)) volume) (c : F₁) (d : F₂) :
    convolutionCommutator φ l B (fun y ↦ f y - c) (fun y ↦ g y - d) =
      convolutionCommutator φ l B f g := by
  have hcs := hasCompactSupport_rescaledMollifier hl hφ_supp
  have hρc : Continuous (rescaledMollifier φ l) :=
    (contDiff_rescaledMollifier l (contDiff_zero.mpr hφ_cont)).continuous
  have hf_ce : ConvolutionExists (rescaledMollifier φ l) f (lsmul ℝ ℝ) volume :=
    hcs.convolutionExists_left (lsmul ℝ ℝ) hρc hf_loc
  have hg_ce : ConvolutionExists (rescaledMollifier φ l) g (lsmul ℝ ℝ) volume :=
    hcs.convolutionExists_left (lsmul ℝ ℝ) hρc hg_loc
  have hfg_ce :
      ConvolutionExists (rescaledMollifier φ l) (fun y ↦ B (f y) (g y)) (lsmul ℝ ℝ) volume :=
    hcs.convolutionExists_left (lsmul ℝ ℝ) hρc hfg_loc
  have hc_ce : ConvolutionExists (rescaledMollifier φ l) (fun _ : E ↦ c) (lsmul ℝ ℝ) volume :=
    hcs.convolutionExists_left (lsmul ℝ ℝ) hρc (locallyIntegrable_const c)
  have hd_ce : ConvolutionExists (rescaledMollifier φ l) (fun _ : E ↦ d) (lsmul ℝ ℝ) volume :=
    hcs.convolutionExists_left (lsmul ℝ ℝ) hρc (locallyIntegrable_const d)
  have hBfd_ce :
      ConvolutionExists (rescaledMollifier φ l) (fun y ↦ B (f y) d) (lsmul ℝ ℝ) volume :=
    hcs.convolutionExists_left (lsmul ℝ ℝ) hρc (locallyIntegrable_clm_comp (B.flip d) hf_loc)
  have hBcg_ce :
      ConvolutionExists (rescaledMollifier φ l) (fun y ↦ B c (g y)) (lsmul ℝ ℝ) volume :=
    hcs.convolutionExists_left (lsmul ℝ ℝ) hρc (locallyIntegrable_clm_comp (B c) hg_loc)
  have hBcd_ce :
      ConvolutionExists (rescaledMollifier φ l) (fun _ : E ↦ B c d) (lsmul ℝ ℝ) volume :=
    hcs.convolutionExists_left (lsmul ℝ ℝ) hρc (locallyIntegrable_const (B c d))
  ext x
  simp only [convolutionCommutator_apply]
  have hf_sub : (rescaledMollifier φ l ⋆[lsmul ℝ ℝ, volume] fun y ↦ f y - c) x =
      (rescaledMollifier φ l ⋆[lsmul ℝ ℝ, volume] f) x - c := by
    rw [show (fun y ↦ f y - c) = f - fun _ ↦ c from rfl,
      convolution_lsmul_sub_apply (hf_ce x) (hc_ce x),
      convolution_rescaledMollifier_const hl hφ_int c x]
  have hg_sub : (rescaledMollifier φ l ⋆[lsmul ℝ ℝ, volume] fun y ↦ g y - d) x =
      (rescaledMollifier φ l ⋆[lsmul ℝ ℝ, volume] g) x - d := by
    rw [show (fun y ↦ g y - d) = g - fun _ ↦ d from rfl,
      convolution_lsmul_sub_apply (hg_ce x) (hd_ce x),
      convolution_rescaledMollifier_const hl hφ_int d x]
  have hfg_eq : (fun y ↦ B (f y - c) (g y - d)) =
      ((fun y ↦ B (f y) (g y)) - (fun y ↦ B (f y) d)) -
        ((fun y ↦ B c (g y)) - (fun _ ↦ B c d)) := by
    ext y; simp only [Pi.sub_apply, map_sub, sub_apply]; abel
  have hfg_conv :
      (rescaledMollifier φ l ⋆[lsmul ℝ ℝ, volume] fun y ↦ B (f y - c) (g y - d)) x =
        (rescaledMollifier φ l ⋆[lsmul ℝ ℝ, volume] fun y ↦ B (f y) (g y)) x -
          B ((rescaledMollifier φ l ⋆[lsmul ℝ ℝ, volume] f) x) d -
          (B c ((rescaledMollifier φ l ⋆[lsmul ℝ ℝ, volume] g) x) - B c d) := by
    rw [hfg_eq,
      convolution_lsmul_sub_apply (convolutionExistsAt_lsmul_sub (hfg_ce x) (hBfd_ce x))
        (convolutionExistsAt_lsmul_sub (hBcg_ce x) (hBcd_ce x)),
      convolution_lsmul_sub_apply (hfg_ce x) (hBfd_ce x),
      convolution_lsmul_sub_apply (hBcg_ce x) (hBcd_ce x)]
    have h1 : (rescaledMollifier φ l ⋆[lsmul ℝ ℝ, volume] fun y ↦ B (f y) d) x =
        B ((rescaledMollifier φ l ⋆[lsmul ℝ ℝ, volume] f) x) d :=
      (B.flip d).convolution_lsmul_comp_comm (hf_ce x)
    have h2 : (rescaledMollifier φ l ⋆[lsmul ℝ ℝ, volume] fun y ↦ B c (g y)) x =
        B c ((rescaledMollifier φ l ⋆[lsmul ℝ ℝ, volume] g) x) :=
      (B c).convolution_lsmul_comp_comm (hg_ce x)
    rw [h1, h2, convolution_rescaledMollifier_const hl hφ_int (B c d) x]
  rw [hf_sub, hg_sub, hfg_conv]
  simp only [map_sub, sub_apply]
  abel

/-- Shift invariance of `MeasureTheory.mollifierCommutator`: subtracting constants
$c, d \in \mathbb{R}$ leaves the scalar commutator unchanged when $\int_E \varphi = 1$. -/
theorem mollifierCommutator_sub_const (hl : 0 < l) (hφ_cont : Continuous φ)
    (hφ_supp : ∀ w : E, 1 ≤ ‖w‖ → φ w = 0) (hφ_int : ∫ w : E, φ w = 1) {f g : E → ℝ}
    (hf_loc : LocallyIntegrable f volume) (hg_loc : LocallyIntegrable g volume)
    (hfg_loc : LocallyIntegrable (fun y ↦ f y * g y) volume) (c d : ℝ) :
    mollifierCommutator φ l (fun y ↦ f y - c) (fun y ↦ g y - d) = mollifierCommutator φ l f g := by
  simp only [mollifierCommutator_eq_convolutionCommutator]
  exact convolutionCommutator_sub_const (ContinuousLinearMap.mul ℝ ℝ) hl hφ_cont hφ_supp hφ_int
    hf_loc hg_loc hfg_loc c d

/-- $C^n$ smoothness of `MeasureTheory.mollifierCommutator` when $\varphi \in C^n(E)$ vanishes
for $\|w\| \ge 1$ and $f, g, fg \in L^1_{\mathrm{loc}}(E)$. -/
theorem contDiff_mollifierCommutator {n : ℕ∞} (hl : 0 < l)
    (hφ_supp : ∀ w : E, 1 ≤ ‖w‖ → φ w = 0) (hφ_diff : ContDiff ℝ n φ) {f g : E → ℝ}
    (hf_loc : LocallyIntegrable f volume) (hg_loc : LocallyIntegrable g volume)
    (hfg_loc : LocallyIntegrable (fun y ↦ f y * g y) volume) :
    ContDiff ℝ n (mollifierCommutator φ l f g) := by
  rw [mollifierCommutator_def]
  exact (contDiff_radialMollification hl hφ_supp hφ_diff hfg_loc).sub
    ((contDiff_radialMollification hl hφ_supp hφ_diff hf_loc).mul
      (contDiff_radialMollification hl hφ_supp hφ_diff hg_loc))

/-- Compact support of `MeasureTheory.mollifierCommutator` when $f$ has compact support. -/
theorem hasCompactSupport_mollifierCommutator (hl : 0 < l)
    (hφ_supp : ∀ w : E, 1 ≤ ‖w‖ → φ w = 0) {f : E → ℝ} (g : E → ℝ)
    (hf_cs : HasCompactSupport f) :
    HasCompactSupport (mollifierCommutator φ l f g) := by
  rw [mollifierCommutator_def]
  have hφ_cs := hasCompactSupport_rescaledMollifier hl hφ_supp
  have hfg_cs : HasCompactSupport (fun y ↦ f y * g y) := hf_cs.mul_right
  have h1 : HasCompactSupport (radialMollification φ l (fun y ↦ f y * g y)) := by
    rw [radialMollification_eq_convolution]
    exact hφ_cs.convolution (lsmul ℝ ℝ) hfg_cs
  have h2 : HasCompactSupport (radialMollification φ l f) := by
    rw [radialMollification_eq_convolution]
    exact hφ_cs.convolution (lsmul ℝ ℝ) hf_cs
  exact h1.sub h2.mul_right

/-- Conti–De Lellis–Székelyhidi quadratic commutator estimate in bilinear generality:
for $f, g$ differentiable on $\overline{B_\ell(x_0)}$ with $\|Df\| \le M_1$, $\|Dg\| \le M_2$,
$\|D^m(\mathrm{comm}_{\varphi,\ell}^B(f, g))(x_0)\| \le
\|B\|\,C_{\mathrm{comm}}(\varphi, m)\,M_1\,M_2\,\ell^{2 - m}$. -/
theorem norm_iteratedFDeriv_convolutionCommutator_le {F₁ F₂ F₃ : Type*} [NormedAddCommGroup F₁]
    [NormedSpace ℝ F₁] [CompleteSpace F₁] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
    [CompleteSpace F₂] [NormedAddCommGroup F₃] [NormedSpace ℝ F₃] [CompleteSpace F₃]
    (B : F₁ →L[ℝ] F₂ →L[ℝ] F₃) {m : ℕ} {M₁ M₂ : ℝ} {x₀ : E} (hl : 0 < l)
    (hφ_supp : ∀ w : E, 1 ≤ ‖w‖ → φ w = 0) (hφ_diff : ContDiff ℝ m φ)
    (hφ_int : ∫ w : E, φ w = 1) {f : E → F₁} {g : E → F₂}
    (hf_loc : LocallyIntegrable f volume) (hg_loc : LocallyIntegrable g volume)
    (hfg_loc : LocallyIntegrable (fun y ↦ B (f y) (g y)) volume)
    (hf_diff : ∀ z ∈ Metric.closedBall x₀ l, DifferentiableAt ℝ f z)
    (hg_diff : ∀ z ∈ Metric.closedBall x₀ l, DifferentiableAt ℝ g z)
    (hf_bnd : ∀ z ∈ Metric.closedBall x₀ l, ‖fderiv ℝ f z‖ ≤ M₁)
    (hg_bnd : ∀ z ∈ Metric.closedBall x₀ l, ‖fderiv ℝ g z‖ ≤ M₂) :
    ‖iteratedFDeriv ℝ m (convolutionCommutator φ l B f g) x₀‖ ≤
      ‖B‖ * mollifierCommutatorConst φ m * M₁ * M₂ * l ^ (2 - (m : ℝ)) := by
  let f₁ : E → F₁ := fun y ↦ f y - f x₀
  let g₁ : E → F₂ := fun y ↦ g y - g x₀
  have hf₁_loc : LocallyIntegrable f₁ volume := hf_loc.sub (locallyIntegrable_const _)
  have hg₁_loc : LocallyIntegrable g₁ volume := hg_loc.sub (locallyIntegrable_const _)
  have hfg₁_loc : LocallyIntegrable (fun y ↦ B (f₁ y) (g₁ y)) volume := by
    have h_eq : (fun y ↦ B (f₁ y) (g₁ y)) =
        ((fun y ↦ B (f y) (g y)) - (fun y ↦ B (f y) (g x₀))) -
          ((fun y ↦ B (f x₀) (g y)) - (fun _ ↦ B (f x₀) (g x₀))) := by
      ext y; simp only [f₁, g₁, Pi.sub_apply, map_sub, sub_apply]; abel
    rw [h_eq]
    exact (hfg_loc.sub (locallyIntegrable_clm_comp (B.flip (g x₀)) hf_loc)).sub
      ((locallyIntegrable_clm_comp (B (f x₀)) hg_loc).sub (locallyIntegrable_const _))
  have hshift := convolutionCommutator_sub_const B hl hφ_diff.continuous hφ_supp hφ_int hf_loc
    hg_loc hfg_loc (f x₀) (g x₀)
  change convolutionCommutator φ l B f₁ g₁ = convolutionCommutator φ l B f g at hshift
  rw [← hshift, convolutionCommutator_def]
  have hc1 : ContDiff ℝ m (rescaledMollifier φ l ⋆[lsmul ℝ ℝ, volume] (fun y ↦ B (f₁ y) (g₁ y))) :=
    contDiff_convolution_rescaledMollifier hl hφ_supp hφ_diff hfg₁_loc
  have hcf₁ : ContDiff ℝ m (rescaledMollifier φ l ⋆[lsmul ℝ ℝ, volume] f₁) :=
    contDiff_convolution_rescaledMollifier hl hφ_supp hφ_diff hf₁_loc
  have hcg₁ : ContDiff ℝ m (rescaledMollifier φ l ⋆[lsmul ℝ ℝ, volume] g₁) :=
    contDiff_convolution_rescaledMollifier hl hφ_supp hφ_diff hg₁_loc
  have hc2 : ContDiff ℝ m (fun x ↦
      B ((rescaledMollifier φ l ⋆[lsmul ℝ ℝ, volume] f₁) x)
        ((rescaledMollifier φ l ⋆[lsmul ℝ ℝ, volume] g₁) x)) :=
    B.isBoundedBilinearMap.contDiff.comp (hcf₁.prodMk hcg₁)
  change ‖iteratedFDeriv ℝ m
      ((rescaledMollifier φ l ⋆[lsmul ℝ ℝ, volume] fun y ↦ B (f₁ y) (g₁ y)) -
        fun x ↦ B ((rescaledMollifier φ l ⋆[lsmul ℝ ℝ, volume] f₁) x)
          ((rescaledMollifier φ l ⋆[lsmul ℝ ℝ, volume] g₁) x)) x₀‖ ≤ _
  rw [iteratedFDeriv_sub_apply hc1.contDiffAt hc2.contDiffAt]
  have hM₁ : 0 ≤ M₁ :=
    (norm_nonneg (fderiv ℝ f x₀)).trans (hf_bnd x₀ (Metric.mem_closedBall_self hl.le))
  have hM₂ : 0 ≤ M₂ :=
    (norm_nonneg (fderiv ℝ g x₀)).trans (hg_bnd x₀ (Metric.mem_closedBall_self hl.le))
  have hf₁_bnd : ∀ z ∈ Metric.closedBall x₀ l, ‖f₁ z‖ ≤ M₁ * l := fun z hz ↦ by
    have hz' : ‖z - x₀‖ ≤ l := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
    exact ((convex_closedBall x₀ l).norm_image_sub_le_of_norm_fderiv_le hf_diff hf_bnd
      (Metric.mem_closedBall_self hl.le) hz).trans (mul_le_mul_of_nonneg_left hz' hM₁)
  have hg₁_bnd : ∀ z ∈ Metric.closedBall x₀ l, ‖g₁ z‖ ≤ M₂ * l := fun z hz ↦ by
    have hz' : ‖z - x₀‖ ≤ l := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
    exact ((convex_closedBall x₀ l).norm_image_sub_le_of_norm_fderiv_le hg_diff hg_bnd
      (Metric.mem_closedBall_self hl.le) hz).trans (mul_le_mul_of_nonneg_left hz' hM₂)
  have ht1 : ‖iteratedFDeriv ℝ m
      (rescaledMollifier φ l ⋆[lsmul ℝ ℝ, volume] fun y ↦ B (f₁ y) (g₁ y)) x₀‖ ≤
      ‖B‖ * mollifierDerivConst φ m * M₁ * M₂ * l ^ (2 - (m : ℝ)) := by
    have hB_bnd : ∀ z ∈ Metric.closedBall x₀ l, ‖B (f₁ z) (g₁ z)‖ ≤ ‖B‖ * (M₁ * l) * (M₂ * l) :=
      fun z hz ↦ (B.le_opNorm₂ (f₁ z) (g₁ z)).trans
        (mul_le_mul (mul_le_mul_of_nonneg_left (hf₁_bnd z hz) (norm_nonneg B))
          (hg₁_bnd z hz) (norm_nonneg _) (mul_nonneg (norm_nonneg B) (mul_nonneg hM₁ hl.le)))
    refine (norm_iteratedFDeriv_convolution_rescaledMollifier_le hl hφ_supp hφ_diff hfg₁_loc
      hB_bnd).trans_eq ?_
    rw [show (2 : ℝ) - (m : ℝ) = 2 + (-(m : ℝ)) by ring, Real.rpow_add hl, Real.rpow_two]
    ring
  have ht2 : ‖iteratedFDeriv ℝ m (fun x ↦
      B ((rescaledMollifier φ l ⋆[lsmul ℝ ℝ, volume] f₁) x)
        ((rescaledMollifier φ l ⋆[lsmul ℝ ℝ, volume] g₁) x)) x₀‖ ≤
      ‖B‖ * (∑ i ∈ Finset.range (m + 1),
        (m.choose i : ℝ) * mollifierDerivConst φ i * mollifierDerivConst φ (m - i)) *
        M₁ * M₂ * l ^ (2 - (m : ℝ)) := by
    have hle := B.norm_iteratedFDeriv_le_of_bilinear hcf₁ hcg₁ x₀ (le_rfl : (m : ℕ∞ω) ≤ m)
    refine hle.trans ?_
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hi_le : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hfi := norm_iteratedFDeriv_convolution_rescaledMollifier_le (m := i) hl hφ_supp
      (hφ_diff.of_le (by exact_mod_cast hi_le)) hf₁_loc hf₁_bnd
    have hgi := norm_iteratedFDeriv_convolution_rescaledMollifier_le (m := m - i) hl hφ_supp
      (hφ_diff.of_le (by exact_mod_cast Nat.sub_le m i)) hg₁_loc hg₁_bnd
    have h_mul := mul_le_mul hfi hgi (norm_nonneg _)
      (mul_nonneg (mul_nonneg (mollifierDerivConst_nonneg φ i) (mul_nonneg hM₁ hl.le))
        (Real.rpow_nonneg hl.le _))
    have h_mul2 := mul_le_mul_of_nonneg_left h_mul
      (mul_nonneg (norm_nonneg B) (Nat.cast_nonneg (m.choose i)))
    refine (le_of_eq (by ring)).trans (h_mul2.trans_eq ?_)
    have h_pow : (l * l ^ (-(i : ℝ))) * (l * l ^ (-((m - i : ℕ) : ℝ))) = l ^ (2 - (m : ℝ)) := by
      have hcast : ((m - i : ℕ) : ℝ) = (m : ℝ) - (i : ℝ) := Nat.cast_sub hi_le
      rw [hcast]
      calc (l * l ^ (-(i : ℝ))) * (l * l ^ (-((m : ℝ) - i)))
          = (l ^ (1 : ℝ) * l ^ (-(i : ℝ))) * (l ^ (1 : ℝ) * l ^ (-((m : ℝ) - i))) := by
            rw [Real.rpow_one]
        _ = l ^ ((1 : ℝ) + -(i : ℝ)) * l ^ ((1 : ℝ) + -((m : ℝ) - i)) := by
            rw [← Real.rpow_add hl, ← Real.rpow_add hl]
        _ = l ^ (((1 : ℝ) + -(i : ℝ)) + ((1 : ℝ) + -((m : ℝ) - i))) := by
            rw [← Real.rpow_add hl]
        _ = l ^ (2 - (m : ℝ)) := by congr 1; ring
    calc ‖B‖ * (m.choose i : ℝ) *
          ((mollifierDerivConst φ i * (M₁ * l) * l ^ (-(i : ℝ))) *
            (mollifierDerivConst φ (m - i) * (M₂ * l) * l ^ (-((m - i : ℕ) : ℝ))))
        = ‖B‖ * ((m.choose i : ℝ) * mollifierDerivConst φ i * mollifierDerivConst φ (m - i)) *
            M₁ * M₂ * ((l * l ^ (-(i : ℝ))) * (l * l ^ (-((m - i : ℕ) : ℝ)))) := by ring
      _ = ‖B‖ * ((m.choose i : ℝ) * mollifierDerivConst φ i * mollifierDerivConst φ (m - i)) *
            M₁ * M₂ * l ^ (2 - (m : ℝ)) := by rw [h_pow]
  calc ‖iteratedFDeriv ℝ m _ x₀ - iteratedFDeriv ℝ m _ x₀‖
      ≤ ‖iteratedFDeriv ℝ m _ x₀‖ + ‖iteratedFDeriv ℝ m _ x₀‖ := norm_sub_le _ _
    _ ≤ _ := (add_le_add ht1 ht2).trans_eq (by rw [mollifierCommutatorConst_apply]; ring)

/-- Conti–De Lellis–Székelyhidi quadratic commutator estimate:
for $f, g$ differentiable on $\overline{B_\ell(x_0)}$ with $\|Df\| \le M_1$, $\|Dg\| \le M_2$,
$\|D^m((fg)^\ell - f^\ell g^\ell)(x_0)\| \le
C_{\mathrm{comm}}(\varphi, m)\,M_1\,M_2\,\ell^{2 - m}$. -/
theorem norm_iteratedFDeriv_mollifierCommutator_le {m : ℕ} {M₁ M₂ : ℝ} {x₀ : E} (hl : 0 < l)
    (hφ_supp : ∀ w : E, 1 ≤ ‖w‖ → φ w = 0) (hφ_diff : ContDiff ℝ m φ)
    (hφ_int : ∫ w : E, φ w = 1) {f g : E → ℝ} (hf_loc : LocallyIntegrable f volume)
    (hg_loc : LocallyIntegrable g volume)
    (hfg_loc : LocallyIntegrable (fun y ↦ f y * g y) volume)
    (hf_diff : ∀ z ∈ Metric.closedBall x₀ l, DifferentiableAt ℝ f z)
    (hg_diff : ∀ z ∈ Metric.closedBall x₀ l, DifferentiableAt ℝ g z)
    (hf_bnd : ∀ z ∈ Metric.closedBall x₀ l, ‖fderiv ℝ f z‖ ≤ M₁)
    (hg_bnd : ∀ z ∈ Metric.closedBall x₀ l, ‖fderiv ℝ g z‖ ≤ M₂) :
    ‖iteratedFDeriv ℝ m (mollifierCommutator φ l f g) x₀‖ ≤
      mollifierCommutatorConst φ m * M₁ * M₂ * l ^ (2 - (m : ℝ)) := by
  rw [mollifierCommutator_eq_convolutionCommutator]
  have h := norm_iteratedFDeriv_convolutionCommutator_le (ContinuousLinearMap.mul ℝ ℝ) hl hφ_supp
    hφ_diff hφ_int hf_loc hg_loc hfg_loc hf_diff hg_diff hf_bnd hg_bnd
  have hM₁ : 0 ≤ M₁ :=
    (norm_nonneg (fderiv ℝ f x₀)).trans (hf_bnd x₀ (Metric.mem_closedBall_self hl.le))
  have hM₂ : 0 ≤ M₂ :=
    (norm_nonneg (fderiv ℝ g x₀)).trans (hg_bnd x₀ (Metric.mem_closedBall_self hl.le))
  have hB : ‖(ContinuousLinearMap.mul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_mul_le ℝ ℝ
  refine h.trans ?_
  have hnonneg : 0 ≤ mollifierCommutatorConst φ m * M₁ * M₂ * l ^ (2 - (m : ℝ)) :=
    mul_nonneg (mul_nonneg (mul_nonneg (mollifierCommutatorConst_nonneg φ m) hM₁) hM₂)
      (Real.rpow_nonneg hl.le _)
  calc ‖(ContinuousLinearMap.mul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)‖ *
        mollifierCommutatorConst φ m * M₁ * M₂ * l ^ (2 - (m : ℝ))
      = ‖(ContinuousLinearMap.mul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)‖ *
          (mollifierCommutatorConst φ m * M₁ * M₂ * l ^ (2 - (m : ℝ))) := by ring
    _ ≤ 1 * (mollifierCommutatorConst φ m * M₁ * M₂ * l ^ (2 - (m : ℝ))) :=
        mul_le_mul_of_nonneg_right hB hnonneg
    _ = mollifierCommutatorConst φ m * M₁ * M₂ * l ^ (2 - (m : ℝ)) := one_mul _

/-- Nonnegativity of the diagonal quadratic commutator $(f^2)^\ell(x) - (f^\ell(x))^2 \ge 0$
for nonnegative unit-mass kernels. -/
theorem mollifierCommutator_self_nonneg (hl : 0 < l) (hφ_nn : ∀ w, 0 ≤ φ w)
    (hφ_cont : Continuous φ) (hφ_supp : ∀ w : E, 1 ≤ ‖w‖ → φ w = 0)
    (hφ_int : ∫ w : E, φ w = 1) {f : E → ℝ} (hf_loc : LocallyIntegrable f volume)
    (hf2_loc : LocallyIntegrable (fun y ↦ f y * f y) volume) (x : E) :
    0 ≤ mollifierCommutator φ l f f x := by
  let c := radialMollification φ l f x
  have hshift := congrFun (mollifierCommutator_sub_const hl hφ_cont hφ_supp hφ_int hf_loc hf_loc
    hf2_loc c c) x
  rw [← hshift, mollifierCommutator_apply]
  have h_mean : radialMollification φ l (fun y ↦ f y - c) x = 0 := by
    rw [radialMollification_sub hl hφ_cont hφ_supp hf_loc (locallyIntegrable_const c) x,
      radialMollification_const_of_integral_eq_one hl hφ_int c x, sub_self]
  rw [h_mean, mul_zero, sub_zero]
  exact radialMollification_nonneg hl.le hφ_nn (fun z ↦ mul_self_nonneg (f z - c)) x

/-- Vanishing witness: `MeasureTheory.mollifierCommutator` vanishes identically whenever the
first argument is constant. -/
theorem mollifierCommutator_const_left (hl : 0 < l) (hφ_int : ∫ w : E, φ w = 1) (c : ℝ)
    (g : E → ℝ) (x : E) :
    mollifierCommutator φ l (fun _ ↦ c) g x = 0 := by
  rw [mollifierCommutator_apply, radialMollification_const_mul,
    radialMollification_const_of_integral_eq_one hl hφ_int c x, sub_self]

/-- Non-vacuity positive witness on any nontrivial finite-dimensional real inner product space $E$:
for $f(y) = g(y) = \langle y, e_0 \rangle$ with $\|e_0\| = 1$ and $\varphi = \widetilde{\Phi}_E$,
the quadratic commutator is strictly positive everywhere. -/
theorem exists_mollifierCommutator_pos [Nontrivial E] (hl : 0 < l) :
    ∃ (φ f : E → ℝ), (∀ w, 0 ≤ φ w) ∧ ContDiff ℝ ∞ φ ∧ (∀ w, 1 ≤ ‖w‖ → φ w = 0) ∧
      (∫ w, φ w = 1) ∧ (∀ w, φ (-w) = φ w) ∧ (∀ x : E, 0 < mollifierCommutator φ l f f x) := by
  obtain ⟨e₀, he₀⟩ := exists_norm_eq (E := E) zero_le_one
  let f : E → ℝ := fun y ↦ @inner ℝ E _ y e₀
  have hφ_supp : ∀ w : E, 1 ≤ ‖w‖ → normalizedRadialBump w = 0 :=
    fun _ ↦ normalizedRadialBump_eq_zero_of_one_le_norm
  have hφ_cont : Continuous (normalizedRadialBump : E → ℝ) :=
    (contDiff_normalizedRadialBump (n := 0)).continuous
  have hf_cont : Continuous f := continuous_id.inner continuous_const
  refine ⟨normalizedRadialBump, f, normalizedRadialBump_nonneg, contDiff_normalizedRadialBump,
    hφ_supp, integral_normalizedRadialBump, normalizedRadialBump_neg, fun x ↦ ?_⟩
  have hshift := congrFun (mollifierCommutator_sub_const hl hφ_cont hφ_supp
    integral_normalizedRadialBump hf_cont.locallyIntegrable hf_cont.locallyIntegrable
    (hf_cont.mul hf_cont).locallyIntegrable (f x) (f x)) x
  rw [← hshift, mollifierCommutator_apply]
  have h_mean : radialMollification normalizedRadialBump l (fun y ↦ f y - f x) x = 0 := by
    rw [radialMollification_apply]
    have h_in : (fun y ↦ (f (x - y) - f x) * rescaledMollifier normalizedRadialBump l y) =
        fun y ↦ -(rescaledMollifier normalizedRadialBump l y * @inner ℝ E _ y e₀) := by
      ext y; simp [f, inner_sub_left]; ring
    rw [h_in, integral_neg, neg_eq_zero]
    have hL := integral_clm_smul_rescaledMollifier_eq_zero normalizedRadialBump_neg l
      (innerSL ℝ e₀)
    simpa [smul_eq_mul, real_inner_comm] using hL
  rw [h_mean, mul_zero, sub_zero, radialMollification_apply]
  have h_cont_int : Continuous (fun y : E ↦
      (f (x - y) - f x) * (f (x - y) - f x) * rescaledMollifier normalizedRadialBump l y) := by
    refine ((hf_cont.comp (continuous_const.sub continuous_id)).sub continuous_const).mul
      ((hf_cont.comp (continuous_const.sub continuous_id)).sub continuous_const) |>.mul ?_
    exact (contDiff_rescaledMollifier l (contDiff_normalizedRadialBump (n := 0))).continuous
  have h_cs_int : HasCompactSupport (fun y : E ↦
      (f (x - y) - f x) * (f (x - y) - f x) * rescaledMollifier normalizedRadialBump l y) :=
    (hasCompactSupport_rescaledMollifier hl hφ_supp).mul_left
  have h_nn_int : ∀ y : E,
      0 ≤ (f (x - y) - f x) * (f (x - y) - f x) * rescaledMollifier normalizedRadialBump l y :=
    fun y ↦ mul_nonneg (mul_self_nonneg _)
      (rescaledMollifier_nonneg hl.le normalizedRadialBump_nonneg y)
  let y₀ : E := (l / 2) • e₀
  have h_y₀_ne :
      (f (x - y₀) - f x) * (f (x - y₀) - f x) *
        rescaledMollifier normalizedRadialBump l y₀ ≠ 0 := by
    have hf_y₀ : f (x - y₀) - f x = -(l / 2) := by
      simp [f, y₀, inner_sub_left, inner_smul_left, he₀]
    have hφ_y₀ : 0 < rescaledMollifier normalizedRadialBump l y₀ := by
      rw [rescaledMollifier_apply, normalizedRadialBump_apply, radialSmoothBump_apply]
      have h_norm : ‖l⁻¹ • y₀‖ = 1 / 2 := by
        dsimp only [y₀]
        rw [smul_smul, norm_smul, he₀, mul_one, Real.norm_of_nonneg (by positivity)]
        field_simp
      have h_pos_glue : 0 < expNegInvGlue (1 - ‖l⁻¹ • y₀‖ ^ 2) := by
        rw [h_norm]
        exact expNegInvGlue.pos_of_pos (by norm_num)
      exact mul_pos (Real.rpow_pos_of_pos hl _) (mul_pos (inv_pos.mpr integral_radialSmoothBump_pos)
        h_pos_glue)
    rw [hf_y₀, show -(l / 2) * -(l / 2) = (l / 2) ^ 2 by ring]
    positivity
  exact h_cont_int.integral_pos_of_hasCompactSupport_nonneg_ne_zero h_cs_int h_nn_int h_y₀_ne

end CommutatorProps

end Commutator

end MeasureTheory
