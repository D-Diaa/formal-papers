module

public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Principal Fourier Symbol of Homogeneous Kernels

Constructs the distributional principal Fourier symbol `MeasureTheory.homogPrincipalSymbol`
($X_\infty(\xi)$) for smooth vector- or operator-valued kernels
$\Phi : \mathbb{R}^d \setminus \{0\} \to E$ ($d \ge 1$) positively homogeneous of degree
$\alpha > -d$ taking values in a complete normed $\mathbb{C}$-vector space $E$, via dyadic
Littlewood–Paley annulus decomposition of the radial smooth cutoff.

For any smooth compactly supported cutoff $\zeta : \mathbb{R}^d \to \mathbb{R}$ equal to $1$ on a
neighborhood of $0$:

1. The cut-off Fourier integral
   $\xi \mapsto \int_{\mathbb{R}^d} e^{-i\langle x, \xi\rangle} \zeta(x)\Phi(x)\,dx$ is smooth and
   globally bounded on $\mathbb{R}^d$, and agrees with `homogPrincipalSymbol Φ ξ` up to
   $O(\|\xi\|^{-M})$ for every $M \in \mathbb{N}$ as $\|\xi\| \to \infty$.
2. `homogPrincipalSymbol Φ` belongs to $C^\infty(\mathbb{R}^d \setminus \{0\}; E)$, is positively
   homogeneous of degree $-(d + \alpha)$ on $\mathbb{R}^d \setminus \{0\}$, and equals the
   $R \to \infty$ limit of
   $\int_{\mathbb{R}^d} e^{-i\langle x, \xi\rangle} \zeta(R^{-1} x)\Phi(x)\,dx$ for every
   $\xi \neq 0$ independently of the choice of cutoff $\zeta$.
3. `homogPrincipalSymbol Φ` is uniquely determined on $\mathbb{R}^d \setminus \{0\}$ by
   $(-(d+\alpha))$-homogeneity together with an $O(\|\xi\|^{-\tau'})$ error bound
   ($\tau' > d + \alpha$), and commutes with every continuous $\mathbb{C}$-linear map
   $L : E \toL[\mathbb{C}] F$.

## Main declarations

- `MeasureTheory.homogPrincipalSymbol`, `MeasureTheory.homogPrincipalSymbol_def`,
  `MeasureTheory.homogPrincipalSymbol_zero`, `MeasureTheory.homogPrincipalSymbol_zero_fun`.
- `MeasureTheory.exists_bound_norm_fourier_of_hasCompactSupport_contDiff`,
  `MeasureTheory.integrable_cutoff_smul_homog`,
  `MeasureTheory.exists_bound_norm_fourier_cutoff_homog`,
  `MeasureTheory.contDiff_fourier_cutoff_homog`.
- `MeasureTheory.exists_bound_norm_fourier_cutoff_sub_homogPrincipalSymbol`,
  `MeasureTheory.homogPrincipalSymbol_smul`,
  `MeasureTheory.tendsto_fourier_cutoff_inv_smul_homogPrincipalSymbol`,
  `MeasureTheory.tendsto_rpow_smul_fourier_cutoff_homogPrincipalSymbol`,
  `MeasureTheory.contDiffOn_homogPrincipalSymbol`,
  `MeasureTheory.homogPrincipalSymbol_eq_of_bound`,
  `ContinuousLinearMap.map_homogPrincipalSymbol`.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set Topology
open scoped BigOperators ENNReal NNReal Pointwise Real RealInnerProductSpace FourierTransform

namespace MeasureTheory

section SchwartzDecay

/-- Rapid decay of the unnormalized Fourier integral of a smooth compactly supported vector-valued
function: for every $M \in \mathbb{N}$ there exists $C \ge 0$ such that
$\|\int e^{-i\langle x, \xi\rangle} f(x)\,dx\| \le C \|\xi\|^{-M}$ for all $\|\xi\| \ge 1$. -/
theorem exists_bound_norm_fourier_of_hasCompactSupport_contDiff {d : ℕ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : EuclideanSpace ℝ (Fin d) → E} (hf_supp : HasCompactSupport f)
    (hf_smooth : ContDiff ℝ (⊤ : ℕ∞) f) (M : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ξ : EuclideanSpace ℝ (Fin d), 1 ≤ ‖ξ‖ →
      ‖∫ x : EuclideanSpace ℝ (Fin d),
          Complex.exp (-Complex.I * (inner ℝ x ξ : ℂ)) • f x‖ ≤
        C * ‖ξ‖ ^ (-(M : ℝ)) := by
  let ψ : SchwartzMap (EuclideanSpace ℝ (Fin d)) E := hf_supp.toSchwartzMap hf_smooth
  let φ : SchwartzMap (EuclideanSpace ℝ (Fin d)) E := 𝓕 ψ
  refine ⟨(2 * Real.pi) ^ M * SchwartzMap.seminorm ℝ M 0 φ, by positivity, fun ξ hξ ↦ ?_⟩
  have hξ_pos : 0 < ‖ξ‖ := lt_of_lt_of_le one_pos hξ
  have hft : (∫ x : EuclideanSpace ℝ (Fin d),
      Complex.exp (-Complex.I * (inner ℝ x ξ : ℂ)) • f x) = φ ((2 * Real.pi)⁻¹ • ξ) := by
    have hcoe : (φ : EuclideanSpace ℝ (Fin d) → E) = 𝓕 (ψ : EuclideanSpace ℝ (Fin d) → E) :=
      SchwartzMap.fourier_coe ψ
    rw [hcoe, Real.fourier_eq]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [HasCompactSupport.toSchwartzMap_toFun hf_supp hf_smooth x]
    congr 1; congr 1
    rw [real_inner_smul_right]
    have hpi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast (mul_pos two_pos Real.pi_pos).ne'
    push_cast; field_simp [hpi]
  rw [hft, Real.rpow_neg hξ_pos.le, Real.rpow_natCast, ← div_eq_mul_inv,
    le_div_iff₀ (pow_pos hξ_pos M)]
  have hsem := SchwartzMap.norm_pow_mul_le_seminorm ℝ φ M ((2 * Real.pi)⁻¹ • ξ)
  rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow, inv_pow] at hsem
  have h2pi_pos : 0 < (2 * Real.pi) ^ M := pow_pos (mul_pos two_pos Real.pi_pos) M
  calc ‖φ ((2 * Real.pi)⁻¹ • ξ)‖ * ‖ξ‖ ^ M
      = (2 * Real.pi) ^ M * (((2 * Real.pi) ^ M)⁻¹ * ‖ξ‖ ^ M * ‖φ ((2 * Real.pi)⁻¹ • ξ)‖) := by
        field_simp [h2pi_pos.ne']
    _ ≤ (2 * Real.pi) ^ M * SchwartzMap.seminorm ℝ M 0 φ :=
        mul_le_mul_of_nonneg_left hsem h2pi_pos.le

private lemma contDiff_and_decay_fourier_of_hasCompactSupport {d : ℕ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : EuclideanSpace ℝ (Fin d) → E} (hf_supp : HasCompactSupport f)
    (hf_smooth : ContDiff ℝ (⊤ : ℕ∞) f) :
    ContDiff ℝ (⊤ : ℕ∞)
      (fun η : EuclideanSpace ℝ (Fin d) ↦
        ∫ x : EuclideanSpace ℝ (Fin d), Complex.exp (-Complex.I * (inner ℝ x η : ℂ)) • f x) ∧
    ∀ k m : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ η : EuclideanSpace ℝ (Fin d),
      ‖η‖ ^ k *
        ‖iteratedFDeriv ℝ m
          (fun z : EuclideanSpace ℝ (Fin d) ↦
            ∫ x : EuclideanSpace ℝ (Fin d), Complex.exp (-Complex.I * (inner ℝ x z : ℂ)) • f x) η‖ ≤
        C := by
  let ψ : SchwartzMap (EuclideanSpace ℝ (Fin d)) E := hf_supp.toSchwartzMap hf_smooth
  let φ : SchwartzMap (EuclideanSpace ℝ (Fin d)) E := 𝓕 ψ
  have hft : (fun η : EuclideanSpace ℝ (Fin d) ↦
      ∫ x : EuclideanSpace ℝ (Fin d), Complex.exp (-Complex.I * (inner ℝ x η : ℂ)) • f x) =
      fun η ↦ φ ((2 * Real.pi)⁻¹ • η) := by
    ext η
    have hcoe : (φ : EuclideanSpace ℝ (Fin d) → E) = 𝓕 (ψ : EuclideanSpace ℝ (Fin d) → E) :=
      SchwartzMap.fourier_coe ψ
    rw [hcoe, Real.fourier_eq]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [HasCompactSupport.toSchwartzMap_toFun hf_supp hf_smooth x]
    congr 1; congr 1
    rw [real_inner_smul_right]
    have hpi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast (mul_pos two_pos Real.pi_pos).ne'
    push_cast; field_simp [hpi]
  rw [hft]
  have hφ_cd : ContDiff ℝ (⊤ : ℕ∞) (φ : EuclideanSpace ℝ (Fin d) → E) := φ.smooth ⊤
  refine ⟨hφ_cd.comp (contDiff_id.const_smul (2 * Real.pi)⁻¹), fun k m ↦ ?_⟩
  refine ⟨(2 * Real.pi) ^ k * ((2 * Real.pi)⁻¹) ^ m * SchwartzMap.seminorm ℝ k m φ,
    by positivity, fun η ↦ ?_⟩
  have hit := congr_fun (iteratedFDeriv_comp_const_smul (i := m) (2 * Real.pi)⁻¹
    (hφ_cd.of_le (mod_cast le_top))) η
  rw [hit, norm_smul, Real.norm_of_nonneg (by positivity)]
  have hsem := SchwartzMap.le_seminorm ℝ k m φ ((2 * Real.pi)⁻¹ • η)
  rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow, inv_pow] at hsem
  have h2pi_pos : 0 < (2 * Real.pi) ^ k := pow_pos (mul_pos two_pos Real.pi_pos) k
  calc ‖η‖ ^ k * (((2 * Real.pi)⁻¹) ^ m * ‖iteratedFDeriv ℝ m (↑φ) ((2 * Real.pi)⁻¹ • η)‖)
      = (2 * Real.pi) ^ k * ((2 * Real.pi)⁻¹) ^ m *
          (((2 * Real.pi) ^ k)⁻¹ * ‖η‖ ^ k * ‖iteratedFDeriv ℝ m (↑φ) ((2 * Real.pi)⁻¹ • η)‖) := by
        field_simp [h2pi_pos.ne']
    _ ≤ (2 * Real.pi) ^ k * ((2 * Real.pi)⁻¹) ^ m * SchwartzMap.seminorm ℝ k m φ :=
        mul_le_mul_of_nonneg_left hsem (by positivity)

end SchwartzDecay

section PrincipalSymbol

/-- The principal Fourier symbol $X_\infty(\xi)$ of a homogeneous kernel
$\Phi : \mathbb{R}^d \to E$, defined for $\xi \neq 0$ as the $R \to \infty$ limit of the radially
cut-off Fourier integrals
$\int_{\mathbb{R}^d} e^{-i\langle x, \xi\rangle} \chi_0(R^{-1} x)\Phi(x)\,dx$ (with $\chi_0$ the
canonical smooth bump equal to $1$ on $\overline{B}(0, 1)$ and supported in $B(0, 2)$), and equal
to $0$ at $\xi = 0$. -/
def homogPrincipalSymbol {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (Φ : EuclideanSpace ℝ (Fin d) → E) (ξ : EuclideanSpace ℝ (Fin d)) : E :=
  if ξ = 0 then 0
  else limUnder atTop fun R : ℝ ↦
    ∫ x : EuclideanSpace ℝ (Fin d),
      Complex.exp (-Complex.I * (inner ℝ x ξ : ℂ)) •
        (((⟨1, 2, zero_lt_one, one_lt_two⟩ :
          ContDiffBump (0 : EuclideanSpace ℝ (Fin d))) (R⁻¹ • x)) • Φ x)

theorem homogPrincipalSymbol_def {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (Φ : EuclideanSpace ℝ (Fin d) → E) (ξ : EuclideanSpace ℝ (Fin d)) :
    homogPrincipalSymbol Φ ξ =
      if ξ = 0 then 0
      else limUnder atTop fun R : ℝ ↦
        ∫ x : EuclideanSpace ℝ (Fin d),
          Complex.exp (-Complex.I * (inner ℝ x ξ : ℂ)) •
            (((⟨1, 2, zero_lt_one, one_lt_two⟩ :
              ContDiffBump (0 : EuclideanSpace ℝ (Fin d))) (R⁻¹ • x)) • Φ x) := by
  rw [homogPrincipalSymbol]

@[simp, grind =]
theorem homogPrincipalSymbol_zero {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (Φ : EuclideanSpace ℝ (Fin d) → E) :
    homogPrincipalSymbol Φ 0 = 0 := by
  simp [homogPrincipalSymbol_def]

@[simp, grind =]
theorem homogPrincipalSymbol_zero_fun {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (ξ : EuclideanSpace ℝ (Fin d)) :
    homogPrincipalSymbol (0 : EuclideanSpace ℝ (Fin d) → E) ξ = 0 := by
  rw [homogPrincipalSymbol_def]
  split_ifs with hξ
  · rfl
  · simp only [Pi.zero_apply, smul_zero, integral_zero]
    exact tendsto_const_nhds.limUnder_eq

/-- Local Bochner integrability of a compactly supported continuous cutoff against a continuous
$\alpha$-homogeneous kernel on $\mathbb{R}^d \setminus \{0\}$ with $\alpha > -d$. -/
theorem integrable_cutoff_smul_homog {d : ℕ} [NeZero d]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {α : ℝ} (hα : -(d : ℝ) < α)
    {Φ : EuclideanSpace ℝ (Fin d) → E}
    (hΦ_cont : ContinuousOn Φ {(0 : EuclideanSpace ℝ (Fin d))}ᶜ)
    (hΦ_hom : ∀ (t : ℝ), 0 < t → ∀ x ≠ 0, Φ (t • x) = (t ^ α) • Φ x)
    {ζ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hζ_supp : HasCompactSupport ζ) (hζ_cont : Continuous ζ) :
    Integrable (fun x ↦ ζ x • Φ x) (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
  have hsphere : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ⊆ {(0 : _)}ᶜ :=
    fun ω hω h0 ↦ by simp [Set.mem_singleton_iff.mp h0] at hω
  obtain ⟨MΦ, hMΦ_sub⟩ := ((isCompact_sphere (0 : EuclideanSpace ℝ (Fin d)) 1).image_of_continuousOn
    (hΦ_cont.mono hsphere)).isBounded.subset_closedBall 0
  let M' : ℝ := max MΦ 0
  obtain ⟨Bζ, hBζ⟩ := hζ_cont.bounded_above_of_compact_support hζ_supp
  obtain ⟨R, hR⟩ := hζ_supp.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
  let R' : ℝ := max R 0 + 1
  have hR'_pos : 0 < R' := by positivity
  have h0_ae : ({(0 : EuclideanSpace ℝ (Fin d))} : Set _)ᶜ ∈ ae volume := by
    rw [mem_ae_iff, compl_compl]; exact measure_singleton 0
  have hmeas : AEStronglyMeasurable (fun x ↦ ζ x • Φ x)
      (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
    have h0_mem : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin d))),
        x ∈ ({(0 : EuclideanSpace ℝ (Fin d))} : Set _)ᶜ := h0_ae
    rw [← Measure.restrict_eq_self_of_ae_mem h0_mem]
    exact (hζ_cont.continuousOn.smul hΦ_cont).aestronglyMeasurable
      isOpen_compl_singleton.measurableSet
  have hdom : Integrable ((Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R').indicator
      (fun x ↦ (Bζ * M') * if 0 ≤ α then R' ^ α else ‖x‖ ^ α)) := by
    rw [integrable_indicator_iff Metric.isOpen_ball.measurableSet]
    by_cases hα0 : 0 ≤ α
    · simp only [hα0, ↓reduceIte]
      exact integrableOn_const (hs := measure_ball_lt_top.ne)
    · simp only [hα0, ↓reduceIte]
      have hα' : -(Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) < α := by
        rwa [finrank_euclideanSpace_fin]
      exact (TauCeti.integrableOn_norm_rpow_ball hα').const_mul _
  refine hdom.mono' hmeas ?_
  filter_upwards [h0_ae] with x hx0
  by_cases hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R'
  · rw [Set.indicator_of_mem hx, norm_smul, Real.norm_eq_abs]
    have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    have hx_lt : ‖x‖ < R' := by simpa [Metric.mem_ball, dist_zero_right] using hx
    let ω : EuclideanSpace ℝ (Fin d) := ‖x‖⁻¹ • x
    have hω_mem : ω ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := by
      simp [ω, norm_smul, inv_mul_cancel₀ hx_pos.ne']
    have hΦω₀ : ‖Φ ω‖ ≤ MΦ := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hMΦ_sub ⟨ω, hω_mem, rfl⟩
    have hΦω : ‖Φ ω‖ ≤ M' := hΦω₀.trans (le_max_left _ _)
    have hΦx : ‖Φ x‖ ≤ M' * ‖x‖ ^ α := by
      have heq : Φ x = (‖x‖ ^ α) • Φ ω := by
        conv_lhs => rw [← smul_inv_smul₀ hx_pos.ne' x]
        exact hΦ_hom ‖x‖ hx_pos ω (smul_ne_zero (inv_ne_zero hx_pos.ne') hx0)
      rw [heq, norm_smul, Real.norm_of_nonneg (Real.rpow_pos_of_pos hx_pos α).le, mul_comm]
      exact mul_le_mul_of_nonneg_right hΦω (Real.rpow_pos_of_pos hx_pos α).le
    have hrp : ‖x‖ ^ α ≤ if 0 ≤ α then R' ^ α else ‖x‖ ^ α := by
      by_cases hα0 : 0 ≤ α
      · simp only [hα0, ↓reduceIte]; exact Real.rpow_le_rpow hx_pos.le hx_lt.le hα0
      · simp [hα0]
    have hζx : |ζ x| ≤ Bζ := by simpa [Real.norm_eq_abs] using hBζ x
    calc |ζ x| * ‖Φ x‖
        ≤ Bζ * (M' * (if 0 ≤ α then R' ^ α else ‖x‖ ^ α)) :=
          mul_le_mul hζx (hΦx.trans (mul_le_mul_of_nonneg_left hrp (le_max_right _ _)))
            (norm_nonneg _) ((norm_nonneg _).trans (hBζ 0))
      _ = (Bζ * M') * if 0 ≤ α then R' ^ α else ‖x‖ ^ α := by ring
  · have hnot : x ∉ tsupport ζ := fun hm ↦ hx (Metric.mem_ball.mpr
      ((Metric.mem_closedBall.mp (hR hm)).trans_lt (by dsimp [R']; linarith [le_max_left R 0])))
    rw [Set.indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport hnot, zero_smul, norm_zero]

private lemma integrable_fourier_cutoff_smul_homog {d : ℕ} [NeZero d]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {α : ℝ} (hα : -(d : ℝ) < α)
    {Φ : EuclideanSpace ℝ (Fin d) → E}
    (hΦ_cont : ContinuousOn Φ {(0 : EuclideanSpace ℝ (Fin d))}ᶜ)
    (hΦ_hom : ∀ (t : ℝ), 0 < t → ∀ x ≠ 0, Φ (t • x) = (t ^ α) • Φ x)
    {ζ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hζ_supp : HasCompactSupport ζ) (hζ_cont : Continuous ζ)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
      Complex.exp (-Complex.I * (inner ℝ x ξ : ℂ)) • (ζ x • Φ x)) := by
  have hint := integrable_cutoff_smul_homog hα hΦ_cont hΦ_hom hζ_supp hζ_cont
  refine hint.norm.mono'
    (((by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin d) ↦
      Complex.exp (-Complex.I * (inner ℝ x ξ : ℂ))).aestronglyMeasurable).smul
      hint.aestronglyMeasurable)
    (Eventually.of_forall fun x ↦ ?_)
  rw [norm_smul, show -Complex.I * (inner ℝ x ξ : ℂ) =
      ((-inner ℝ x ξ : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, one_mul]

/-- Global uniform boundedness on $\mathbb{R}^d$ of the cut-off Fourier integral of a continuous
$\alpha$-homogeneous kernel ($\alpha > -d$). -/
theorem exists_bound_norm_fourier_cutoff_homog {d : ℕ} [NeZero d]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {α : ℝ} (hα : -(d : ℝ) < α)
    {Φ : EuclideanSpace ℝ (Fin d) → E}
    (hΦ_cont : ContinuousOn Φ {(0 : EuclideanSpace ℝ (Fin d))}ᶜ)
    (hΦ_hom : ∀ (t : ℝ), 0 < t → ∀ x ≠ 0, Φ (t • x) = (t ^ α) • Φ x)
    {ζ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hζ_supp : HasCompactSupport ζ) (hζ_cont : Continuous ζ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ ξ : EuclideanSpace ℝ (Fin d),
      ‖∫ x : EuclideanSpace ℝ (Fin d),
          Complex.exp (-Complex.I * (inner ℝ x ξ : ℂ)) • (ζ x • Φ x)‖ ≤ B := by
  have hint := integrable_cutoff_smul_homog hα hΦ_cont hΦ_hom hζ_supp hζ_cont
  refine ⟨∫ x, ‖ζ x • Φ x‖, integral_nonneg fun _ ↦ norm_nonneg _, fun ξ ↦ ?_⟩
  calc ‖∫ x, Complex.exp (-Complex.I * (inner ℝ x ξ : ℂ)) • (ζ x • Φ x)‖
      ≤ ∫ x, ‖Complex.exp (-Complex.I * (inner ℝ x ξ : ℂ)) • (ζ x • Φ x)‖ :=
        norm_integral_le_integral_norm _
    _ = ∫ x, ‖ζ x • Φ x‖ := by
        refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        dsimp only
        rw [norm_smul, show -Complex.I * (inner ℝ x ξ : ℂ) =
            ((-inner ℝ x ξ : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, one_mul]

/-- Scaling identity for cut-off Fourier integrals of $\alpha$-homogeneous kernels ($\alpha > -d$):
dilating the cutoff by $r > 0$ scales the Fourier integral by $r^{-(d+\alpha)}$ at $r^{-1} \xi$. -/
private lemma fourier_cutoff_smul_homog_eq {d : ℕ} [NeZero d]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {α : ℝ} {Φ : EuclideanSpace ℝ (Fin d) → E}
    (hΦ_hom : ∀ (t : ℝ), 0 < t → ∀ x ≠ 0, Φ (t • x) = (t ^ α) • Φ x)
    (ζ : EuclideanSpace ℝ (Fin d) → ℝ)
    {r : ℝ} (hr : 0 < r) (ξ : EuclideanSpace ℝ (Fin d)) :
    (∫ x : EuclideanSpace ℝ (Fin d),
        Complex.exp (-Complex.I * (inner ℝ x ξ : ℂ)) • (ζ (r • x) • Φ x)) =
      (r ^ (-(d : ℝ) - α)) •
        ∫ y : EuclideanSpace ℝ (Fin d),
          Complex.exp (-Complex.I * (inner ℝ y (r⁻¹ • ξ) : ℂ)) • (ζ y • Φ y) := by
  let g : EuclideanSpace ℝ (Fin d) → E := fun y ↦
    Complex.exp (-Complex.I * (inner ℝ y (r⁻¹ • ξ) : ℂ)) • (ζ y • Φ y)
  have hcomp := Measure.integral_comp_smul_of_nonneg (μ := volume) g r (hR := hr.le)
  rw [finrank_euclideanSpace_fin] at hcomp
  have h0_ae : ({(0 : EuclideanSpace ℝ (Fin d))} : Set _)ᶜ ∈ ae volume := by
    rw [mem_ae_iff, compl_compl]; exact measure_singleton 0
  have hae : (fun x ↦ g (r • x)) =ᵐ[volume] fun x ↦
      (r ^ α) • (Complex.exp (-Complex.I * (inner ℝ x ξ : ℂ)) • (ζ (r • x) • Φ x)) := by
    filter_upwards [h0_ae] with x hx0
    dsimp only [g]
    rw [real_inner_smul_left, real_inner_smul_right,
      show r * (r⁻¹ * inner ℝ x ξ) = inner ℝ x ξ by field_simp [hr.ne'],
      hΦ_hom r hr x hx0]
    simp only [← Complex.coe_smul, smul_smul]
    congr 1; ring
  rw [integral_congr_ae hae, integral_smul] at hcomp
  have hcancel := congr_arg (fun v : E ↦ (r ^ (-α)) • v) hcomp
  rw [smul_smul, ← Real.rpow_add hr, neg_add_cancel, Real.rpow_zero, one_smul, smul_smul,
    ← Real.rpow_natCast r d, ← Real.rpow_neg hr.le, ← Real.rpow_add hr,
    show -α + -(d : ℝ) = -(d : ℝ) - α by ring] at hcancel
  exact hcancel

/-- Canonical unit-to-double-radius bump $\chi_0$ on $\mathbb{R}^d$. -/
private def stdBump (d : ℕ) : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) :=
  ⟨1, 2, zero_lt_one, one_lt_two⟩

/-- Dyadic annulus function
$\psi_1(x) = (\chi_0(x) - \chi_0(2x)) \Phi(x) \in C_c^\infty(\mathbb{R}^d, E)$. -/
private def dyadicAnnulusPiece {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (Φ : EuclideanSpace ℝ (Fin d) → E) (x : EuclideanSpace ℝ (Fin d)) : E :=
  (stdBump d x - stdBump d ((2 : ℝ) • x)) • Φ x

private lemma hasCompactSupport_and_contDiff_cutoff_diff_smul {d : ℕ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {Φ : EuclideanSpace ℝ (Fin d) → E}
    (hΦ_smooth : ContDiffOn ℝ (⊤ : ℕ∞) Φ {(0 : EuclideanSpace ℝ (Fin d))}ᶜ)
    {ω : EuclideanSpace ℝ (Fin d) → ℝ}
    (hω_supp : HasCompactSupport ω) (hω_smooth : ContDiff ℝ (⊤ : ℕ∞) ω)
    (hω_zero : ω =ᶠ[nhds 0] 0) :
    HasCompactSupport (fun x ↦ ω x • Φ x) ∧ ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ ω x • Φ x) := by
  refine ⟨hω_supp.smul_right, contDiff_iff_contDiffAt.mpr fun x ↦ ?_⟩
  by_cases hx0 : x = 0
  · subst hx0
    refine (contDiffAt_const (c := (0 : E))).congr_of_eventuallyEq ?_
    filter_upwards [hω_zero] with y hy
    simp [hy]
  · exact hω_smooth.contDiffAt.smul
      (hΦ_smooth.contDiffAt (isOpen_compl_singleton.mem_nhds hx0))

private lemma hasCompactSupport_and_contDiff_dyadicAnnulusPiece {d : ℕ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {Φ : EuclideanSpace ℝ (Fin d) → E}
    (hΦ_smooth : ContDiffOn ℝ (⊤ : ℕ∞) Φ {(0 : EuclideanSpace ℝ (Fin d))}ᶜ) :
    HasCompactSupport (dyadicAnnulusPiece Φ) ∧ ContDiff ℝ (⊤ : ℕ∞) (dyadicAnnulusPiece Φ) := by
  let b := stdBump d
  have hb_supp : HasCompactSupport (fun x : EuclideanSpace ℝ (Fin d) ↦ b x - b ((2 : ℝ) • x)) := by
    have h2 : HasCompactSupport (fun x : EuclideanSpace ℝ (Fin d) ↦ b ((2 : ℝ) • x)) :=
      b.hasCompactSupport.comp_homeomorph (Homeomorph.smul (Units.mk0 (2 : ℝ) two_ne_zero))
    exact b.hasCompactSupport.sub h2
  have hb_smooth :
      ContDiff ℝ (⊤ : ℕ∞) (fun x : EuclideanSpace ℝ (Fin d) ↦ b x - b ((2 : ℝ) • x)) :=
    b.contDiff.sub (b.contDiff.comp (contDiff_id.const_smul (2 : ℝ)))
  have hb_zero : (fun x : EuclideanSpace ℝ (Fin d) ↦ b x - b ((2 : ℝ) • x)) =ᶠ[nhds 0] 0 := by
    filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin d))
      (by norm_num : (0 : ℝ) < 1 / 2)] with x hx
    have hx_norm : ‖x‖ < 1 / 2 := by simpa [Metric.mem_ball, dist_zero_right] using hx
    have h1 : b x = 1 := b.one_of_mem_closedBall (by
      dsimp only [b, stdBump]; rw [Metric.mem_closedBall, dist_zero_right]; linarith)
    have h2 : b ((2 : ℝ) • x) = 1 := b.one_of_mem_closedBall (by
      dsimp only [b, stdBump]
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg two_pos.le]
      linarith)
    simp [h1, h2]
  exact hasCompactSupport_and_contDiff_cutoff_diff_smul hΦ_smooth hb_supp hb_smooth hb_zero

/-- Fourier transform of the dyadic annulus piece $\psi_1 = (\chi_0 - \chi_0(2\cdot))\Phi$. -/
private def dyadicFourierWavelet {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (Φ : EuclideanSpace ℝ (Fin d) → E) (η : EuclideanSpace ℝ (Fin d)) : E :=
  ∫ x : EuclideanSpace ℝ (Fin d),
    Complex.exp (-Complex.I * (inner ℝ x η : ℂ)) • dyadicAnnulusPiece Φ x

/-- Nonnegative-scale dyadic sum $\sum_{n=0}^\infty 2^{-n(d+\alpha)} W(2^{-n}\xi)$, which equals
$\int e^{-i\langle x,\xi\rangle} \chi_0(x)\Phi(x)\,dx$ on all of $\mathbb{R}^d$. -/
private def dyadicSumNonneg {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (α : ℝ) (Φ : EuclideanSpace ℝ (Fin d) → E) (ξ : EuclideanSpace ℝ (Fin d)) : E :=
  ∑' n : ℕ, ((2 : ℝ) ^ (-(n : ℝ) * ((d : ℝ) + α))) •
    dyadicFourierWavelet Φ (((2 : ℝ) ^ (-(n : ℝ))) • ξ)

/-- Positive-scale dyadic tail $\sum_{k=0}^\infty 2^{(k+1)(d+\alpha)} W(2^{k+1}\xi)$ for
$\xi \neq 0$. -/
private def dyadicSumPos {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (α : ℝ) (Φ : EuclideanSpace ℝ (Fin d) → E) (ξ : EuclideanSpace ℝ (Fin d)) : E :=
  ∑' k : ℕ, ((2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * ((d : ℝ) + α))) •
    dyadicFourierWavelet Φ (((2 : ℝ) ^ ((k + 1 : ℕ) : ℝ)) • ξ)

/-- Total dyadic series $S_\alpha(\xi) = \mathrm{dyadicSumNonneg} + \mathrm{dyadicSumPos}$ for
$\xi \neq 0$. -/
private def dyadicSymbolSeries {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (α : ℝ) (Φ : EuclideanSpace ℝ (Fin d) → E) (ξ : EuclideanSpace ℝ (Fin d)) : E :=
  dyadicSumNonneg α Φ ξ + dyadicSumPos α Φ ξ

private lemma fourier_stdBump_eq_dyadicSumNonneg {d : ℕ} [NeZero d]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {α : ℝ} (hα : -(d : ℝ) < α) {Φ : EuclideanSpace ℝ (Fin d) → E}
    (hΦ_smooth : ContDiffOn ℝ (⊤ : ℕ∞) Φ {(0 : EuclideanSpace ℝ (Fin d))}ᶜ)
    (hΦ_hom : ∀ (t : ℝ), 0 < t → ∀ x ≠ 0, Φ (t • x) = (t ^ α) • Φ x) :
    ContDiff ℝ (⊤ : ℕ∞) (dyadicSumNonneg α Φ) ∧
    ∀ ξ : EuclideanSpace ℝ (Fin d),
      (∫ x : EuclideanSpace ℝ (Fin d),
          Complex.exp (-Complex.I * (inner ℝ x ξ : ℂ)) • (stdBump d x • Φ x)) =
        dyadicSumNonneg α Φ ξ := by
  have hτ : 0 < (d : ℝ) + α := by linarith
  obtain ⟨hψ_supp, hψ_smooth⟩ := hasCompactSupport_and_contDiff_dyadicAnnulusPiece hΦ_smooth
  obtain ⟨hW_cd, hW_dec⟩ := contDiff_and_decay_fourier_of_hasCompactSupport hψ_supp hψ_smooth
  have hcd : ContDiff ℝ (⊤ : ℕ∞) (dyadicSumNonneg α Φ) := by
    refine contDiff_iff_forall_nat_le.mpr fun m _ ↦ ?_
    choose C hC0 hC using fun k : ℕ ↦ hW_dec 0 k
    let r : ℕ → ℝ := fun k ↦ (2 : ℝ) ^ (-(((d : ℝ) + α) + (k : ℝ)))
    have hr_lt : ∀ k : ℕ, r k < 1 := fun k ↦
      Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith [Nat.cast_nonneg (α := ℝ) k])
    have hr_nn : ∀ k : ℕ, 0 ≤ r k := fun k ↦ (Real.rpow_pos_of_pos two_pos _).le
    refine contDiff_tsum
      (v := fun (k n : ℕ) ↦ C k * (r k) ^ n)
      (fun n ↦ ((hW_cd.comp (contDiff_id.const_smul ((2 : ℝ) ^ (-(n : ℝ))))).const_smul
        ((2 : ℝ) ^ (-(n : ℝ) * ((d : ℝ) + α)))).of_le (WithTop.coe_le_coe.mpr le_top))
      (fun k _ ↦ (summable_geometric_of_lt_one (hr_nn k) (hr_lt k)).mul_left (C k))
      fun k n ξ _ ↦ ?_
    have hc1 : ContDiff ℝ k (fun z : EuclideanSpace ℝ (Fin d) ↦
        dyadicFourierWavelet Φ (((2 : ℝ) ^ (-(n : ℝ))) • z)) :=
      (hW_cd.comp (contDiff_id.const_smul _)).of_le (mod_cast le_top)
    rw [iteratedFDeriv_const_smul_apply' hc1.contDiffAt]
    have hit := congr_fun (iteratedFDeriv_comp_const_smul (i := k) ((2 : ℝ) ^ (-(n : ℝ)))
      (hW_cd.of_le (mod_cast le_top))) ξ
    dsimp only [dyadicFourierWavelet] at hit ⊢
    rw [hit, norm_smul, norm_smul, Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg (by positivity)]
    have hbd := hC k (((2 : ℝ) ^ (-(n : ℝ))) • ξ)
    rw [pow_zero, one_mul] at hbd
    have hpow :
        (2 : ℝ) ^ (-(n : ℝ) * ((d : ℝ) + α)) * ((2 : ℝ) ^ (-(n : ℝ))) ^ k = (r k) ^ n := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ (-(n : ℝ))) k, ← Real.rpow_mul two_pos.le,
        ← Real.rpow_add two_pos, ← Real.rpow_natCast (r k) n]
      dsimp only [r]; rw [← Real.rpow_mul two_pos.le]; congr 1; ring
    calc (2 : ℝ) ^ (-(n : ℝ) * ((d : ℝ) + α)) *
          (((2 : ℝ) ^ (-(n : ℝ))) ^ k *
            ‖iteratedFDeriv ℝ k
              (fun z ↦ ∫ x, Complex.exp (-Complex.I * (inner ℝ x z : ℂ)) • dyadicAnnulusPiece Φ x)
              (((2 : ℝ) ^ (-(n : ℝ))) • ξ)‖)
        = (r k) ^ n *
            ‖iteratedFDeriv ℝ k
              (fun z ↦ ∫ x, Complex.exp (-Complex.I * (inner ℝ x z : ℂ)) • dyadicAnnulusPiece Φ x)
              (((2 : ℝ) ^ (-(n : ℝ))) • ξ)‖ := by rw [← mul_assoc, hpow]
      _ ≤ C k * (r k) ^ n := by
          rw [mul_comm]; exact mul_le_mul_of_nonneg_right hbd (pow_nonneg (hr_nn k) n)
  refine ⟨hcd, fun ξ ↦ ?_⟩
  obtain ⟨C₀, hC₀_nn, hC₀_bd⟩ := hW_dec 0 0
  have hsumm : Summable fun n : ℕ ↦ ((2 : ℝ) ^ (-(n : ℝ) * ((d : ℝ) + α))) •
      dyadicFourierWavelet Φ (((2 : ℝ) ^ (-(n : ℝ))) • ξ) := by
    refine Summable.of_norm_bounded
      ((summable_geometric_of_lt_one (Real.rpow_pos_of_pos two_pos _).le
        (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hτ))).mul_left C₀)
      fun n ↦ ?_
    rw [norm_smul, Real.norm_of_nonneg (Real.rpow_pos_of_pos two_pos _).le]
    have hbd := hC₀_bd (((2 : ℝ) ^ (-(n : ℝ))) • ξ)
    rw [pow_zero, one_mul, norm_iteratedFDeriv_zero] at hbd
    have hpow : (2 : ℝ) ^ (-(n : ℝ) * ((d : ℝ) + α)) =
        ((2 : ℝ) ^ (-((d : ℝ) + α))) ^ n := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]; congr 1; ring
    dsimp only [dyadicFourierWavelet]
    rw [hpow, mul_comm]
    exact mul_le_mul_of_nonneg_right hbd (pow_nonneg (Real.rpow_pos_of_pos two_pos _).le n)
  obtain ⟨B₀, hB₀_nn, hB₀_bd⟩ := exists_bound_norm_fourier_cutoff_homog hα
    hΦ_smooth.continuousOn hΦ_hom (stdBump d).hasCompactSupport (stdBump d).continuous
  let ω₁ : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ stdBump d x - stdBump d ((2 : ℝ) • x)
  have hω₁_supp : HasCompactSupport ω₁ :=
    (stdBump d).hasCompactSupport.sub
      ((stdBump d).hasCompactSupport.comp_homeomorph
        (Homeomorph.smul (Units.mk0 (2 : ℝ) two_ne_zero)))
  have hω₁_cont : Continuous ω₁ :=
    (stdBump d).continuous.sub ((stdBump d).continuous.comp (continuous_id.const_smul (2 : ℝ)))
  have hterm : ∀ j : ℕ,
      (∫ x : EuclideanSpace ℝ (Fin d),
        Complex.exp (-Complex.I * (inner ℝ x ξ : ℂ)) • (ω₁ (((2 : ℝ) ^ j) • x) • Φ x)) =
      ((2 : ℝ) ^ (-(j : ℝ) * ((d : ℝ) + α))) •
        dyadicFourierWavelet Φ (((2 : ℝ) ^ (-(j : ℝ))) • ξ) := fun j ↦ by
    have hsc := fourier_cutoff_smul_homog_eq hΦ_hom ω₁ (pow_pos two_pos j) ξ
    rw [hsc, ← Real.rpow_natCast 2 j, ← Real.rpow_neg two_pos.le]
    congr 1
    rw [← Real.rpow_mul two_pos.le]; congr 1; ring
  have hpart : ∀ N : ℕ,
      (∫ x : EuclideanSpace ℝ (Fin d),
        Complex.exp (-Complex.I * (inner ℝ x ξ : ℂ)) • (stdBump d x • Φ x)) -
      (∑ j ∈ Finset.range N, ((2 : ℝ) ^ (-(j : ℝ) * ((d : ℝ) + α))) •
        dyadicFourierWavelet Φ (((2 : ℝ) ^ (-(j : ℝ))) • ξ)) =
      ((2 : ℝ) ^ (-(N : ℝ) * ((d : ℝ) + α))) •
        ∫ y : EuclideanSpace ℝ (Fin d),
          Complex.exp (-Complex.I * (inner ℝ y ((((2 : ℝ) ^ N)⁻¹) • ξ) : ℂ)) •
            (stdBump d y • Φ y) := fun N ↦ by
    have htele : ∀ x : EuclideanSpace ℝ (Fin d),
        stdBump d x = (∑ j ∈ Finset.range N, ω₁ (((2 : ℝ) ^ j) • x)) +
          stdBump d (((2 : ℝ) ^ N) • x) := fun x ↦ by
      induction N with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, ih]
        dsimp only [ω₁]
        rw [pow_succ', mul_smul]
        ring
    have hint_j : ∀ j ∈ Finset.range N, Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
        Complex.exp (-Complex.I * (inner ℝ x ξ : ℂ)) • (ω₁ (((2 : ℝ) ^ j) • x) • Φ x)) :=
      fun j _ ↦ integrable_fourier_cutoff_smul_homog hα hΦ_smooth.continuousOn hΦ_hom
        (ζ := fun x ↦ ω₁ (((2 : ℝ) ^ j) • x))
        (hω₁_supp.comp_homeomorph
          (Homeomorph.smul (Units.mk0 ((2 : ℝ) ^ j) (pow_ne_zero j two_ne_zero))))
        (hω₁_cont.comp (continuous_id.const_smul ((2 : ℝ) ^ j))) ξ
    have hint_rem : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
        Complex.exp (-Complex.I * (inner ℝ x ξ : ℂ)) • (stdBump d (((2 : ℝ) ^ N) • x) • Φ x)) :=
      integrable_fourier_cutoff_smul_homog hα hΦ_smooth.continuousOn hΦ_hom
        (ζ := fun x ↦ stdBump d (((2 : ℝ) ^ N) • x))
        ((stdBump d).hasCompactSupport.comp_homeomorph
          (Homeomorph.smul (Units.mk0 ((2 : ℝ) ^ N) (pow_ne_zero N two_ne_zero))))
        ((stdBump d).continuous.comp (continuous_id.const_smul ((2 : ℝ) ^ N))) ξ
    have hsplit_int : (∫ x : EuclideanSpace ℝ (Fin d),
        Complex.exp (-Complex.I * (inner ℝ x ξ : ℂ)) • (stdBump d x • Φ x)) =
        (∑ j ∈ Finset.range N, ∫ x,
          Complex.exp (-Complex.I * (inner ℝ x ξ : ℂ)) • (ω₁ (((2 : ℝ) ^ j) • x) • Φ x)) +
        ∫ x, Complex.exp (-Complex.I * (inner ℝ x ξ : ℂ)) •
          (stdBump d (((2 : ℝ) ^ N) • x) • Φ x) := by
      have hcongr : (fun x : EuclideanSpace ℝ (Fin d) ↦
          Complex.exp (-Complex.I * (inner ℝ x ξ : ℂ)) • (stdBump d x • Φ x)) =
          fun x ↦ (∑ j ∈ Finset.range N,
            Complex.exp (-Complex.I * (inner ℝ x ξ : ℂ)) • (ω₁ (((2 : ℝ) ^ j) • x) • Φ x)) +
            Complex.exp (-Complex.I * (inner ℝ x ξ : ℂ)) •
              (stdBump d (((2 : ℝ) ^ N) • x) • Φ x) := by
        ext x; rw [htele x, add_smul, smul_add, Finset.sum_smul, Finset.smul_sum]
      rw [hcongr, integral_add (integrable_finsetSum _ hint_j) hint_rem,
        integral_finsetSum _ hint_j]
    rw [hsplit_int]
    simp_rw [hterm]
    rw [add_sub_cancel_left]
    have hsc := fourier_cutoff_smul_homog_eq hΦ_hom (stdBump d) (pow_pos two_pos N) ξ
    rw [hsc, ← Real.rpow_natCast 2 N, ← Real.rpow_mul two_pos.le]
    congr 2; ring
  have hlim_rem : Tendsto (fun N : ℕ ↦
      (∫ x : EuclideanSpace ℝ (Fin d),
        Complex.exp (-Complex.I * (inner ℝ x ξ : ℂ)) • (stdBump d x • Φ x)) -
      ∑ j ∈ Finset.range N, ((2 : ℝ) ^ (-(j : ℝ) * ((d : ℝ) + α))) •
        dyadicFourierWavelet Φ (((2 : ℝ) ^ (-(j : ℝ))) • ξ)) atTop (nhds 0) := by
    refine squeeze_zero_norm
      (a := fun N : ℕ ↦ B₀ * ((2 : ℝ) ^ (-((d : ℝ) + α))) ^ N)
      (fun N ↦ ?_) ?_
    · rw [hpart N, norm_smul, Real.norm_of_nonneg (Real.rpow_pos_of_pos two_pos _).le]
      have hpow :
          (2 : ℝ) ^ (-(N : ℝ) * ((d : ℝ) + α)) = ((2 : ℝ) ^ (-((d : ℝ) + α))) ^ N := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]; congr 1; ring
      rw [hpow, mul_comm]
      exact mul_le_mul_of_nonneg_right (hB₀_bd _)
        (pow_nonneg (Real.rpow_pos_of_pos two_pos _).le N)
    · simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.rpow_pos_of_pos two_pos _).le
        (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hτ))).const_mul B₀
  have hlim_sum := hsumm.hasSum.tendsto_sum_nat
  exact sub_eq_zero.mp (tendsto_nhds_unique
    ((tendsto_const_nhds.sub hlim_sum).congr fun N ↦ rfl) hlim_rem)

private lemma exists_bound_norm_dyadicSumPos {d : ℕ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {α : ℝ} (hα : -(d : ℝ) < α) {Φ : EuclideanSpace ℝ (Fin d) → E}
    (hΦ_smooth : ContDiffOn ℝ (⊤ : ℕ∞) Φ {(0 : EuclideanSpace ℝ (Fin d))}ᶜ) (M : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ξ : EuclideanSpace ℝ (Fin d), 1 ≤ ‖ξ‖ →
      ‖dyadicSumPos α Φ ξ‖ ≤ C * ‖ξ‖ ^ (-(M : ℝ)) := by
  have hτ : 0 < (d : ℝ) + α := by linarith
  obtain ⟨hψ_supp, hψ_smooth⟩ := hasCompactSupport_and_contDiff_dyadicAnnulusPiece hΦ_smooth
  obtain ⟨_, hW_dec⟩ := contDiff_and_decay_fourier_of_hasCompactSupport hψ_supp hψ_smooth
  let N : ℕ := ⌈(d : ℝ) + α⌉₊ + M + 1
  have hN_sub : 1 ≤ (N : ℝ) - ((d : ℝ) + α) := by
    have := Nat.le_ceil ((d : ℝ) + α); push_cast [N]; linarith
  obtain ⟨CW, hCW_nn, hCW_bd⟩ := hW_dec N 0
  let q : ℝ := (2 : ℝ) ^ (((d : ℝ) + α) - (N : ℝ))
  have hq_pos : 0 < q := Real.rpow_pos_of_pos two_pos _
  have hq_lt : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  refine ⟨CW * q * (1 - q)⁻¹, by positivity, fun ξ hξ ↦ ?_⟩
  have hξ_pos : 0 < ‖ξ‖ := lt_of_lt_of_le one_pos hξ
  have hterm_bd : ∀ k : ℕ,
      ‖((2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * ((d : ℝ) + α))) •
          dyadicFourierWavelet Φ (((2 : ℝ) ^ ((k + 1 : ℕ) : ℝ)) • ξ)‖ ≤
        (CW * ‖ξ‖ ^ (-(N : ℝ)) * q) * q ^ k := fun k ↦ by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    have hbd := hCW_bd (((2 : ℝ) ^ ((k + 1 : ℕ) : ℝ)) • ξ)
    rw [norm_iteratedFDeriv_zero, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow] at hbd
    have hpos_pow : 0 < ((2 : ℝ) ^ ((k + 1 : ℕ) : ℝ)) ^ N * ‖ξ‖ ^ N :=
      mul_pos (pow_pos (Real.rpow_pos_of_pos two_pos _) N) (pow_pos hξ_pos N)
    have hW_le : ‖dyadicFourierWavelet Φ (((2 : ℝ) ^ ((k + 1 : ℕ) : ℝ)) • ξ)‖ ≤
        CW * (((2 : ℝ) ^ ((k + 1 : ℕ) : ℝ)) ^ N)⁻¹ * ‖ξ‖ ^ (-(N : ℝ)) := by
      dsimp only [dyadicFourierWavelet]
      rw [Real.rpow_neg hξ_pos.le, Real.rpow_natCast ‖ξ‖ N, mul_assoc, ← mul_inv,
        ← div_eq_mul_inv, le_div_iff₀ hpos_pow, mul_comm]
      exact hbd
    have h2p : (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * ((d : ℝ) + α)) *
        (((2 : ℝ) ^ ((k + 1 : ℕ) : ℝ)) ^ N)⁻¹ = q * q ^ k := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ ((k + 1 : ℕ) : ℝ)) N, ← Real.rpow_mul two_pos.le,
        ← Real.rpow_neg two_pos.le, ← Real.rpow_add two_pos, ← pow_succ',
        ← Real.rpow_natCast q (k + 1)]
      dsimp only [q]; rw [← Real.rpow_mul two_pos.le]; congr 1; ring
    calc (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * ((d : ℝ) + α)) *
          ‖dyadicFourierWavelet Φ (((2 : ℝ) ^ ((k + 1 : ℕ) : ℝ)) • ξ)‖
        ≤ (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * ((d : ℝ) + α)) *
            (CW * (((2 : ℝ) ^ ((k + 1 : ℕ) : ℝ)) ^ N)⁻¹ * ‖ξ‖ ^ (-(N : ℝ))) :=
          mul_le_mul_of_nonneg_left hW_le (by positivity)
      _ = CW * ‖ξ‖ ^ (-(N : ℝ)) *
            ((2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * ((d : ℝ) + α)) *
              (((2 : ℝ) ^ ((k + 1 : ℕ) : ℝ)) ^ N)⁻¹) := by ring
      _ = (CW * ‖ξ‖ ^ (-(N : ℝ)) * q) * q ^ k := by rw [h2p]; ring
  have hgeom : Summable (fun k : ℕ ↦ (CW * ‖ξ‖ ^ (-(N : ℝ)) * q) * q ^ k) :=
    (summable_geometric_of_lt_one hq_pos.le hq_lt).mul_left _
  have hN_le_M : ‖ξ‖ ^ (-(N : ℝ)) ≤ ‖ξ‖ ^ (-(M : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hξ (by push_cast [N]; linarith)
  calc ‖dyadicSumPos α Φ ξ‖
      ≤ ∑' k : ℕ, ‖((2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * ((d : ℝ) + α))) •
          dyadicFourierWavelet Φ (((2 : ℝ) ^ ((k + 1 : ℕ) : ℝ)) • ξ)‖ :=
        norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_bd hgeom)
    _ ≤ ∑' k : ℕ, (CW * ‖ξ‖ ^ (-(N : ℝ)) * q) * q ^ k :=
        Summable.tsum_le_tsum hterm_bd
          (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_bd hgeom) hgeom
    _ = CW * q * (1 - q)⁻¹ * ‖ξ‖ ^ (-(N : ℝ)) := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one hq_pos.le hq_lt]; ring
    _ ≤ CW * q * (1 - q)⁻¹ * ‖ξ‖ ^ (-(M : ℝ)) :=
        mul_le_mul_of_nonneg_left hN_le_M (by positivity)

private lemma summable_dyadicSumPos {d : ℕ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (α : ℝ) {Φ : EuclideanSpace ℝ (Fin d) → E}
    (hΦ_smooth : ContDiffOn ℝ (⊤ : ℕ∞) Φ {(0 : EuclideanSpace ℝ (Fin d))}ᶜ)
    {ξ : EuclideanSpace ℝ (Fin d)} (hξ : ξ ≠ 0) :
    Summable fun k : ℕ ↦ ((2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * ((d : ℝ) + α))) •
      dyadicFourierWavelet Φ (((2 : ℝ) ^ ((k + 1 : ℕ) : ℝ)) • ξ) := by
  obtain ⟨hψ_supp, hψ_smooth⟩ := hasCompactSupport_and_contDiff_dyadicAnnulusPiece hΦ_smooth
  obtain ⟨_, hW_dec⟩ := contDiff_and_decay_fourier_of_hasCompactSupport hψ_supp hψ_smooth
  let N : ℕ := ⌈(d : ℝ) + α⌉₊ + 1
  have hN_sub : 1 ≤ (N : ℝ) - ((d : ℝ) + α) := by
    have := Nat.le_ceil ((d : ℝ) + α); push_cast [N]; linarith
  obtain ⟨CW, _, hCW_bd⟩ := hW_dec N 0
  let q : ℝ := (2 : ℝ) ^ (((d : ℝ) + α) - (N : ℝ))
  have hq_pos : 0 < q := Real.rpow_pos_of_pos two_pos _
  have hq_lt : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have hξ_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
  refine Summable.of_norm_bounded
    ((summable_geometric_of_lt_one hq_pos.le hq_lt).mul_left (CW * (‖ξ‖ ^ N)⁻¹ * q)) fun k ↦ ?_
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  have hbd := hCW_bd (((2 : ℝ) ^ ((k + 1 : ℕ) : ℝ)) • ξ)
  rw [norm_iteratedFDeriv_zero, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow] at hbd
  have hpos_pow : 0 < ((2 : ℝ) ^ ((k + 1 : ℕ) : ℝ)) ^ N * ‖ξ‖ ^ N :=
    mul_pos (pow_pos (Real.rpow_pos_of_pos two_pos _) N) (pow_pos hξ_pos N)
  have hW_le : ‖dyadicFourierWavelet Φ (((2 : ℝ) ^ ((k + 1 : ℕ) : ℝ)) • ξ)‖ ≤
      CW * (((2 : ℝ) ^ ((k + 1 : ℕ) : ℝ)) ^ N)⁻¹ * (‖ξ‖ ^ N)⁻¹ := by
    dsimp only [dyadicFourierWavelet]
    rw [mul_assoc, ← mul_inv, ← div_eq_mul_inv, le_div_iff₀ hpos_pow, mul_comm]
    exact hbd
  have h2p : (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * ((d : ℝ) + α)) *
      (((2 : ℝ) ^ ((k + 1 : ℕ) : ℝ)) ^ N)⁻¹ = q * q ^ k := by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ ((k + 1 : ℕ) : ℝ)) N, ← Real.rpow_mul two_pos.le,
      ← Real.rpow_neg two_pos.le, ← Real.rpow_add two_pos, ← pow_succ',
      ← Real.rpow_natCast q (k + 1)]
    dsimp only [q]; rw [← Real.rpow_mul two_pos.le]; congr 1; ring
  calc (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * ((d : ℝ) + α)) *
        ‖dyadicFourierWavelet Φ (((2 : ℝ) ^ ((k + 1 : ℕ) : ℝ)) • ξ)‖
      ≤ (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * ((d : ℝ) + α)) *
          (CW * (((2 : ℝ) ^ ((k + 1 : ℕ) : ℝ)) ^ N)⁻¹ * (‖ξ‖ ^ N)⁻¹) :=
        mul_le_mul_of_nonneg_left hW_le (by positivity)
    _ = CW * (‖ξ‖ ^ N)⁻¹ *
          ((2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * ((d : ℝ) + α)) *
            (((2 : ℝ) ^ ((k + 1 : ℕ) : ℝ)) ^ N)⁻¹) := by ring
    _ = (CW * (‖ξ‖ ^ N)⁻¹ * q) * q ^ k := by rw [h2p]; ring

private lemma exists_bound_norm_fourier_cutoff_sub_dyadicSymbolSeries {d : ℕ} [NeZero d]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {α : ℝ} (hα : -(d : ℝ) < α) {Φ : EuclideanSpace ℝ (Fin d) → E}
    (hΦ_smooth : ContDiffOn ℝ (⊤ : ℕ∞) Φ {(0 : EuclideanSpace ℝ (Fin d))}ᶜ)
    (hΦ_hom : ∀ (t : ℝ), 0 < t → ∀ x ≠ 0, Φ (t • x) = (t ^ α) • Φ x)
    {ζ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hζ_supp : HasCompactSupport ζ) (hζ_smooth : ContDiff ℝ (⊤ : ℕ∞) ζ)
    (hζ_one : ζ =ᶠ[nhds 0] 1) (M : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ξ : EuclideanSpace ℝ (Fin d), 1 ≤ ‖ξ‖ →
      ‖(∫ x : EuclideanSpace ℝ (Fin d),
          Complex.exp (-Complex.I * (inner ℝ x ξ : ℂ)) • (ζ x • Φ x)) -
        dyadicSymbolSeries α Φ ξ‖ ≤ C * ‖ξ‖ ^ (-(M : ℝ)) := by
  let ω : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ ζ x - stdBump d x
  have hω_zero : ω =ᶠ[nhds 0] 0 := by
    filter_upwards [hζ_one, (stdBump d).eventuallyEq_one] with x hx1 hx2
    simp [ω, hx1, hx2]
  obtain ⟨hδ_supp, hδ_smooth⟩ := hasCompactSupport_and_contDiff_cutoff_diff_smul hΦ_smooth
    (hζ_supp.sub (stdBump d).hasCompactSupport) (hζ_smooth.sub (stdBump d).contDiff) hω_zero
  obtain ⟨C₁, hC₁, hbd₁⟩ := exists_bound_norm_fourier_of_hasCompactSupport_contDiff
    hδ_supp hδ_smooth M
  obtain ⟨C₂, hC₂, hbd₂⟩ := exists_bound_norm_dyadicSumPos hα hΦ_smooth M
  have hstd_eq := (fourier_stdBump_eq_dyadicSumNonneg hα hΦ_smooth hΦ_hom).2
  refine ⟨C₁ + C₂, by positivity, fun ξ hξ ↦ ?_⟩
  have hint_ζ := integrable_fourier_cutoff_smul_homog hα hΦ_smooth.continuousOn hΦ_hom
    hζ_supp hζ_smooth.continuous ξ
  have hint_b := integrable_fourier_cutoff_smul_homog hα hΦ_smooth.continuousOn hΦ_hom
    (stdBump d).hasCompactSupport (stdBump d).continuous ξ
  have hdiff_int : (∫ x : EuclideanSpace ℝ (Fin d),
      Complex.exp (-Complex.I * (inner ℝ x ξ : ℂ)) • (ζ x • Φ x)) -
      (∫ x, Complex.exp (-Complex.I * (inner ℝ x ξ : ℂ)) • (stdBump d x • Φ x)) =
      ∫ x, Complex.exp (-Complex.I * (inner ℝ x ξ : ℂ)) • (ω x • Φ x) := by
    rw [← integral_sub hint_ζ hint_b]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only [ω]; rw [sub_smul, smul_sub]
  have hdecomp : (∫ x : EuclideanSpace ℝ (Fin d),
      Complex.exp (-Complex.I * (inner ℝ x ξ : ℂ)) • (ζ x • Φ x)) -
      dyadicSymbolSeries α Φ ξ =
      (∫ x, Complex.exp (-Complex.I * (inner ℝ x ξ : ℂ)) • (ω x • Φ x)) -
      dyadicSumPos α Φ ξ := by
    rw [dyadicSymbolSeries, ← hstd_eq ξ, ← hdiff_int]; abel
  rw [hdecomp]
  calc ‖(∫ x, Complex.exp (-Complex.I * (inner ℝ x ξ : ℂ)) • (ω x • Φ x)) -
          dyadicSumPos α Φ ξ‖
      ≤ ‖∫ x, Complex.exp (-Complex.I * (inner ℝ x ξ : ℂ)) • (ω x • Φ x)‖ +
        ‖dyadicSumPos α Φ ξ‖ := norm_sub_le _ _
    _ ≤ C₁ * ‖ξ‖ ^ (-(M : ℝ)) + C₂ * ‖ξ‖ ^ (-(M : ℝ)) := add_le_add (hbd₁ ξ hξ) (hbd₂ ξ hξ)
    _ = (C₁ + C₂) * ‖ξ‖ ^ (-(M : ℝ)) := by ring

private lemma dyadicSymbolSeries_two_smul {d : ℕ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {α : ℝ} (hα : -(d : ℝ) < α) {Φ : EuclideanSpace ℝ (Fin d) → E}
    (hΦ_smooth : ContDiffOn ℝ (⊤ : ℕ∞) Φ {(0 : EuclideanSpace ℝ (Fin d))}ᶜ)
    {ξ : EuclideanSpace ℝ (Fin d)} (hξ : ξ ≠ 0) :
    dyadicSymbolSeries α Φ ((2 : ℝ) • ξ) =
      ((2 : ℝ) ^ (-(d : ℝ) - α)) • dyadicSymbolSeries α Φ ξ := by
  have hτ : 0 < (d : ℝ) + α := by linarith
  obtain ⟨hψ_supp, hψ_smooth⟩ := hasCompactSupport_and_contDiff_dyadicAnnulusPiece hΦ_smooth
  obtain ⟨_, hW_dec⟩ := contDiff_and_decay_fourier_of_hasCompactSupport hψ_supp hψ_smooth
  obtain ⟨C₀, _, hC₀_bd⟩ := hW_dec 0 0
  have hsumm_nn : ∀ η : EuclideanSpace ℝ (Fin d),
      Summable fun n : ℕ ↦ ((2 : ℝ) ^ (-(n : ℝ) * ((d : ℝ) + α))) •
        dyadicFourierWavelet Φ (((2 : ℝ) ^ (-(n : ℝ))) • η) := fun η ↦ by
    refine Summable.of_norm_bounded
      ((summable_geometric_of_lt_one (Real.rpow_pos_of_pos two_pos _).le
        (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hτ))).mul_left C₀)
      fun n ↦ ?_
    rw [norm_smul, Real.norm_of_nonneg (Real.rpow_pos_of_pos two_pos _).le]
    have hbd := hC₀_bd (((2 : ℝ) ^ (-(n : ℝ))) • η)
    rw [pow_zero, one_mul, norm_iteratedFDeriv_zero] at hbd
    have hpow :
        (2 : ℝ) ^ (-(n : ℝ) * ((d : ℝ) + α)) = ((2 : ℝ) ^ (-((d : ℝ) + α))) ^ n := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]; congr 1; ring
    dsimp only [dyadicFourierWavelet]
    rw [hpow, mul_comm]
    exact mul_le_mul_of_nonneg_right hbd (pow_nonneg (Real.rpow_pos_of_pos two_pos _).le n)
  have hsumm_pos_ξ := summable_dyadicSumPos α hΦ_smooth hξ
  have hnn_split : dyadicSumNonneg α Φ ((2 : ℝ) • ξ) =
      dyadicFourierWavelet Φ ((2 : ℝ) • ξ) +
      ((2 : ℝ) ^ (-(d : ℝ) - α)) • dyadicSumNonneg α Φ ξ := by
    rw [dyadicSumNonneg, (hsumm_nn ((2 : ℝ) • ξ)).tsum_eq_zero_add]
    simp only [Nat.cast_zero, neg_zero, zero_mul, Real.rpow_zero, one_smul]
    congr 1
    rw [dyadicSumNonneg, ← (hsumm_nn ξ).tsum_const_smul ((2 : ℝ) ^ (-(d : ℝ) - α))]
    refine tsum_congr fun n ↦ ?_
    rw [smul_smul ((2 : ℝ) ^ (-(d : ℝ) - α)), ← Real.rpow_add two_pos, smul_smul]
    congr 1
    · push_cast; congr 1; ring
    · congr 1; congr 1
      rw [show (2 : ℝ) ^ (-((n + 1 : ℕ) : ℝ)) * 2 =
            (2 : ℝ) ^ (-((n + 1 : ℕ) : ℝ)) * (2 : ℝ) ^ (1 : ℝ) by rw [Real.rpow_one],
        ← Real.rpow_add two_pos]
      congr 1; push_cast; ring
  have hpos_split : ((2 : ℝ) ^ (-(d : ℝ) - α)) • dyadicSumPos α Φ ξ =
      dyadicFourierWavelet Φ ((2 : ℝ) • ξ) + dyadicSumPos α Φ ((2 : ℝ) • ξ) := by
    rw [dyadicSumPos, hsumm_pos_ξ.tsum_eq_zero_add, smul_add]
    congr 1
    · simp only [zero_add, Nat.cast_one, one_mul, Real.rpow_one, smul_smul,
        ← Real.rpow_add two_pos]
      rw [show -(d : ℝ) - α + ((d : ℝ) + α) = 0 by ring, Real.rpow_zero, one_smul]
    · rw [dyadicSumPos,
        ← ((summable_nat_add_iff 1).mpr hsumm_pos_ξ).tsum_const_smul ((2 : ℝ) ^ (-(d : ℝ) - α))]
      refine tsum_congr fun k ↦ ?_
      rw [smul_smul ((2 : ℝ) ^ (-(d : ℝ) - α)), ← Real.rpow_add two_pos, smul_smul]
      congr 1
      · push_cast; congr 1; ring
      · congr 1; congr 1
        rw [show (2 : ℝ) ^ ((k + 1 : ℕ) : ℝ) * 2 =
              (2 : ℝ) ^ ((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (1 : ℝ) by rw [Real.rpow_one],
          ← Real.rpow_add two_pos]
        congr 1; push_cast; ring
  rw [dyadicSymbolSeries, dyadicSymbolSeries, hnn_split, smul_add, hpos_split]; abel

private lemma dyadicSymbolSeries_smul {d : ℕ} [NeZero d]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {α : ℝ} (hα : -(d : ℝ) < α) {Φ : EuclideanSpace ℝ (Fin d) → E}
    (hΦ_smooth : ContDiffOn ℝ (⊤ : ℕ∞) Φ {(0 : EuclideanSpace ℝ (Fin d))}ᶜ)
    (hΦ_hom : ∀ (t : ℝ), 0 < t → ∀ x ≠ 0, Φ (t • x) = (t ^ α) • Φ x)
    {t : ℝ} (ht : 0 < t) {ξ : EuclideanSpace ℝ (Fin d)} (hξ : ξ ≠ 0) :
    dyadicSymbolSeries α Φ (t • ξ) = (t ^ (-(d : ℝ) - α)) • dyadicSymbolSeries α Φ ξ := by
  have hpow2 : ∀ (m : ℕ) {η : EuclideanSpace ℝ (Fin d)}, η ≠ 0 →
      dyadicSymbolSeries α Φ (((2 : ℝ) ^ m) • η) =
        (((2 : ℝ) ^ m) ^ (-(d : ℝ) - α)) • dyadicSymbolSeries α Φ η := fun m ↦ by
    induction m with
    | zero => intro η _; simp
    | succ m ih =>
      intro η hη
      rw [pow_succ', mul_smul, dyadicSymbolSeries_two_smul hα hΦ_smooth
        (smul_ne_zero (pow_ne_zero m two_ne_zero) hη), ih hη, smul_smul,
        Real.mul_rpow two_pos.le (pow_nonneg two_pos.le m)]
  have hlim_seq : ∀ {η : EuclideanSpace ℝ (Fin d)}, η ≠ 0 →
       ∀ {ζ : EuclideanSpace ℝ (Fin d) → ℝ}, HasCompactSupport ζ → ContDiff ℝ (⊤ : ℕ∞) ζ →
        ζ =ᶠ[nhds 0] 1 →
      Tendsto (fun m : ℕ ↦ (((2 : ℝ) ^ m) ^ ((d : ℝ) + α)) •
        ∫ x : EuclideanSpace ℝ (Fin d),
          Complex.exp (-Complex.I * (inner ℝ x (((2 : ℝ) ^ m) • η) : ℂ)) • (ζ x • Φ x))
        atTop (nhds (dyadicSymbolSeries α Φ η)) := by
    intro η hη ζ hζ_supp hζ_smooth hζ_one
    have hη_pos : 0 < ‖η‖ := norm_pos_iff.mpr hη
    let M : ℕ := ⌈(d : ℝ) + α⌉₊ + 1
    obtain ⟨C, _, hbd⟩ := exists_bound_norm_fourier_cutoff_sub_dyadicSymbolSeries hα
      hΦ_smooth hΦ_hom hζ_supp hζ_smooth hζ_one M
    have hbig : ∀ᶠ m : ℕ in atTop, 1 ≤ ‖((2 : ℝ) ^ m) • η‖ := by
      have htop : Tendsto (fun m : ℕ ↦ (2 : ℝ) ^ m * ‖η‖) atTop atTop :=
        (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).atTop_mul_const hη_pos
      filter_upwards [htop.eventually_ge_atTop 1] with m hm
      rwa [norm_smul, Real.norm_of_nonneg (by positivity)]
    rw [← tendsto_sub_nhds_zero_iff]
    let q : ℝ := (2 : ℝ) ^ (((d : ℝ) + α) - (M : ℝ))
    have hq_pos : 0 < q := Real.rpow_pos_of_pos two_pos _
    have hq_lt : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two
      (by have := Nat.le_ceil ((d : ℝ) + α); push_cast [M]; linarith)
    have hg0 : Tendsto (fun m : ℕ ↦ (C * ‖η‖ ^ (-(M : ℝ))) * q ^ m) atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq_pos.le hq_lt).const_mul
        (C * ‖η‖ ^ (-(M : ℝ)))
    refine squeeze_zero_norm' (hbig.mono fun m hm ↦ ?_) hg0
    have hrew : (((2 : ℝ) ^ m) ^ ((d : ℝ) + α)) •
        (∫ x, Complex.exp (-Complex.I * (inner ℝ x (((2 : ℝ) ^ m) • η) : ℂ)) • (ζ x • Φ x)) -
        dyadicSymbolSeries α Φ η =
        (((2 : ℝ) ^ m) ^ ((d : ℝ) + α)) •
          ((∫ x, Complex.exp (-Complex.I * (inner ℝ x (((2 : ℝ) ^ m) • η) : ℂ)) • (ζ x • Φ x)) -
            dyadicSymbolSeries α Φ (((2 : ℝ) ^ m) • η)) := by
      rw [smul_sub, hpow2 m hη, smul_smul, ← Real.rpow_add (pow_pos two_pos m),
        show (d : ℝ) + α + (-(d : ℝ) - α) = 0 by ring, Real.rpow_zero, one_smul]
    rw [hrew, norm_smul, Real.norm_of_nonneg (by positivity)]
    calc ((2 : ℝ) ^ m) ^ ((d : ℝ) + α) *
          ‖(∫ x, Complex.exp (-Complex.I * (inner ℝ x (((2 : ℝ) ^ m) • η) : ℂ)) • (ζ x • Φ x)) -
            dyadicSymbolSeries α Φ (((2 : ℝ) ^ m) • η)‖
        ≤ ((2 : ℝ) ^ m) ^ ((d : ℝ) + α) * (C * ‖((2 : ℝ) ^ m) • η‖ ^ (-(M : ℝ))) :=
          mul_le_mul_of_nonneg_left (hbd _ hm) (by positivity)
      _ = (C * ‖η‖ ^ (-(M : ℝ))) * q ^ m := by
          rw [norm_smul, Real.norm_of_nonneg (by positivity),
            Real.mul_rpow (by positivity) hη_pos.le,
            show ((2 : ℝ) ^ m) ^ ((d : ℝ) + α) *
                (C * (((2 : ℝ) ^ m) ^ (-(M : ℝ)) * ‖η‖ ^ (-(M : ℝ)))) =
              (C * ‖η‖ ^ (-(M : ℝ))) *
                (((2 : ℝ) ^ m) ^ ((d : ℝ) + α) * ((2 : ℝ) ^ m) ^ (-(M : ℝ))) by ring,
            ← Real.rpow_add (pow_pos two_pos m), ← Real.rpow_natCast 2 m,
            ← Real.rpow_mul two_pos.le, ← Real.rpow_natCast q m]
          dsimp only [q]; rw [← Real.rpow_mul two_pos.le]; congr 2; ring
  let ζt : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ stdBump d (t • x)
  have hζt_supp : HasCompactSupport ζt :=
    (stdBump d).hasCompactSupport.comp_homeomorph (Homeomorph.smul (Units.mk0 t ht.ne'))
  have hζt_smooth : ContDiff ℝ (⊤ : ℕ∞) ζt :=
    (stdBump d).contDiff.comp (contDiff_id.const_smul t)
  have hζt_one : ζt =ᶠ[nhds 0] 1 := by
    have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ t • x) := by fun_prop
    have htend : Tendsto (fun x : EuclideanSpace ℝ (Fin d) ↦ t • x) (nhds 0) (nhds 0) := by
      simpa using hcont.tendsto 0
    exact htend.eventually (stdBump d).eventuallyEq_one
  have hlim1 := hlim_seq (smul_ne_zero ht.ne' hξ) hζt_supp hζt_smooth hζt_one
  have hlim2 := (hlim_seq hξ (stdBump d).hasCompactSupport (stdBump d).contDiff
    (stdBump d).eventuallyEq_one).const_smul (t ^ (-(d : ℝ) - α))
  refine tendsto_nhds_unique hlim1 (hlim2.congr fun m ↦ ?_)
  dsimp only [ζt]
  have hsc := fourier_cutoff_smul_homog_eq hΦ_hom (stdBump d) ht (((2 : ℝ) ^ m) • (t • ξ))
  have harg : t⁻¹ • (((2 : ℝ) ^ m) • (t • ξ)) = ((2 : ℝ) ^ m) • ξ := by
    rw [smul_comm, inv_smul_smul₀ ht.ne']
  rw [harg] at hsc
  rw [hsc, smul_smul, mul_comm, ← smul_smul]

private lemma tendsto_fourier_cutoff_inv_smul_dyadicSymbolSeries {d : ℕ} [NeZero d]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {α : ℝ} (hα : -(d : ℝ) < α) {Φ : EuclideanSpace ℝ (Fin d) → E}
    (hΦ_smooth : ContDiffOn ℝ (⊤ : ℕ∞) Φ {(0 : EuclideanSpace ℝ (Fin d))}ᶜ)
    (hΦ_hom : ∀ (t : ℝ), 0 < t → ∀ x ≠ 0, Φ (t • x) = (t ^ α) • Φ x)
    {ζ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hζ_supp : HasCompactSupport ζ) (hζ_smooth : ContDiff ℝ (⊤ : ℕ∞) ζ)
    (hζ_one : ζ =ᶠ[nhds 0] 1)
    {ξ : EuclideanSpace ℝ (Fin d)} (hξ : ξ ≠ 0) :
    Tendsto (fun R : ℝ ↦
      ∫ x : EuclideanSpace ℝ (Fin d),
        Complex.exp (-Complex.I * (inner ℝ x ξ : ℂ)) • (ζ (R⁻¹ • x) • Φ x))
      atTop (nhds (dyadicSymbolSeries α Φ ξ)) := by
  have hξ_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
  let M : ℕ := ⌈(d : ℝ) + α⌉₊ + 1
  obtain ⟨C, _, hbd⟩ := exists_bound_norm_fourier_cutoff_sub_dyadicSymbolSeries hα
    hΦ_smooth hΦ_hom hζ_supp hζ_smooth hζ_one M
  rw [← tendsto_sub_nhds_zero_iff]
  refine squeeze_zero_norm'
    (a := fun R : ℝ ↦ (C * ‖ξ‖ ^ (-(M : ℝ))) * R ^ (((d : ℝ) + α) - (M : ℝ))) ?_ ?_
  · filter_upwards [eventually_ge_atTop (max 1 ‖ξ‖⁻¹)] with R hR
    have hR_pos : 0 < R := lt_of_lt_of_le one_pos ((le_max_left _ _).trans hR)
    have hRξ_ge : 1 ≤ ‖R • ξ‖ := by
      rw [norm_smul, Real.norm_of_nonneg hR_pos.le]
      have := mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hR) hξ_pos.le
      rwa [inv_mul_cancel₀ hξ_pos.ne'] at this
    have hsc := fourier_cutoff_smul_homog_eq hΦ_hom ζ (inv_pos.mpr hR_pos) ξ
    rw [inv_inv, Real.inv_rpow hR_pos.le, ← Real.rpow_neg hR_pos.le,
      show -(-(d : ℝ) - α) = (d : ℝ) + α by ring] at hsc
    have hrew : (∫ x, Complex.exp (-Complex.I * (inner ℝ x ξ : ℂ)) • (ζ (R⁻¹ • x) • Φ x)) -
        dyadicSymbolSeries α Φ ξ =
        (R ^ ((d : ℝ) + α)) •
          ((∫ y, Complex.exp (-Complex.I * (inner ℝ y (R • ξ) : ℂ)) • (ζ y • Φ y)) -
            dyadicSymbolSeries α Φ (R • ξ)) := by
      rw [hsc, smul_sub, dyadicSymbolSeries_smul hα hΦ_smooth hΦ_hom hR_pos hξ, smul_smul,
        ← Real.rpow_add hR_pos, show (d : ℝ) + α + (-(d : ℝ) - α) = 0 by ring,
        Real.rpow_zero, one_smul]
    rw [hrew, norm_smul, Real.norm_of_nonneg (by positivity)]
    calc R ^ ((d : ℝ) + α) *
          ‖(∫ y, Complex.exp (-Complex.I * (inner ℝ y (R • ξ) : ℂ)) • (ζ y • Φ y)) -
            dyadicSymbolSeries α Φ (R • ξ)‖
        ≤ R ^ ((d : ℝ) + α) * (C * ‖R • ξ‖ ^ (-(M : ℝ))) :=
          mul_le_mul_of_nonneg_left (hbd _ hRξ_ge) (by positivity)
      _ = (C * ‖ξ‖ ^ (-(M : ℝ))) * R ^ (((d : ℝ) + α) - (M : ℝ)) := by
          rw [norm_smul, Real.norm_of_nonneg hR_pos.le, Real.mul_rpow hR_pos.le hξ_pos.le,
            show R ^ ((d : ℝ) + α) * (C * (R ^ (-(M : ℝ)) * ‖ξ‖ ^ (-(M : ℝ)))) =
              (C * ‖ξ‖ ^ (-(M : ℝ))) * (R ^ ((d : ℝ) + α) * R ^ (-(M : ℝ))) by ring,
            ← Real.rpow_add hR_pos]
          rfl
  · have hexp_neg : 0 < -(((d : ℝ) + α) - (M : ℝ)) := by
      have := Nat.le_ceil ((d : ℝ) + α); push_cast [M]; linarith
    simpa [neg_neg] using (tendsto_rpow_neg_atTop hexp_neg).const_mul (C * ‖ξ‖ ^ (-(M : ℝ)))

private lemma homogPrincipalSymbol_eq_dyadicSymbolSeries {d : ℕ} [NeZero d]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {α : ℝ} (hα : -(d : ℝ) < α) {Φ : EuclideanSpace ℝ (Fin d) → E}
    (hΦ_smooth : ContDiffOn ℝ (⊤ : ℕ∞) Φ {(0 : EuclideanSpace ℝ (Fin d))}ᶜ)
    (hΦ_hom : ∀ (t : ℝ), 0 < t → ∀ x ≠ 0, Φ (t • x) = (t ^ α) • Φ x)
    {ξ : EuclideanSpace ℝ (Fin d)} (hξ : ξ ≠ 0) :
    homogPrincipalSymbol Φ ξ = dyadicSymbolSeries α Φ ξ := by
  rw [homogPrincipalSymbol_def]; simp only [hξ, ↓reduceIte]
  exact (tendsto_fourier_cutoff_inv_smul_dyadicSymbolSeries hα hΦ_smooth hΦ_hom
    (stdBump d).hasCompactSupport (stdBump d).contDiff (stdBump d).eventuallyEq_one hξ).limUnder_eq

/-- Smoothness on all of $\mathbb{R}^d$ of the cut-off Fourier integral of a smooth
$\alpha$-homogeneous kernel ($\alpha > -d$). -/
theorem contDiff_fourier_cutoff_homog {d : ℕ} [NeZero d]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {α : ℝ} (hα : -(d : ℝ) < α) {Φ : EuclideanSpace ℝ (Fin d) → E}
    (hΦ_smooth : ContDiffOn ℝ (⊤ : ℕ∞) Φ {(0 : EuclideanSpace ℝ (Fin d))}ᶜ)
    (hΦ_hom : ∀ (t : ℝ), 0 < t → ∀ x ≠ 0, Φ (t • x) = (t ^ α) • Φ x)
    {ζ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hζ_supp : HasCompactSupport ζ) (hζ_smooth : ContDiff ℝ (⊤ : ℕ∞) ζ)
    (hζ_one : ζ =ᶠ[nhds 0] 1) :
    ContDiff ℝ (⊤ : ℕ∞) fun ξ : EuclideanSpace ℝ (Fin d) ↦
      ∫ x : EuclideanSpace ℝ (Fin d),
        Complex.exp (-Complex.I * (inner ℝ x ξ : ℂ)) • (ζ x • Φ x) := by
  let ω : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ ζ x - stdBump d x
  have hω_zero : ω =ᶠ[nhds 0] 0 := by
    filter_upwards [hζ_one, (stdBump d).eventuallyEq_one] with x hx1 hx2
    simp [ω, hx1, hx2]
  obtain ⟨hδ_supp, hδ_smooth⟩ := hasCompactSupport_and_contDiff_cutoff_diff_smul hΦ_smooth
    (hζ_supp.sub (stdBump d).hasCompactSupport) (hζ_smooth.sub (stdBump d).contDiff) hω_zero
  obtain ⟨hδ_cd, _⟩ := contDiff_and_decay_fourier_of_hasCompactSupport hδ_supp hδ_smooth
  obtain ⟨hstd_cd, hstd_eq⟩ := fourier_stdBump_eq_dyadicSumNonneg hα hΦ_smooth hΦ_hom
  have heq : (fun ξ : EuclideanSpace ℝ (Fin d) ↦
      ∫ x : EuclideanSpace ℝ (Fin d),
        Complex.exp (-Complex.I * (inner ℝ x ξ : ℂ)) • (ζ x • Φ x)) =
      fun ξ ↦ (∫ x, Complex.exp (-Complex.I * (inner ℝ x ξ : ℂ)) • (ω x • Φ x)) +
        dyadicSumNonneg α Φ ξ := by
    ext ξ
    have hint_ζ := integrable_fourier_cutoff_smul_homog hα hΦ_smooth.continuousOn hΦ_hom
      hζ_supp hζ_smooth.continuous ξ
    have hint_b := integrable_fourier_cutoff_smul_homog hα hΦ_smooth.continuousOn hΦ_hom
      (stdBump d).hasCompactSupport (stdBump d).continuous ξ
    rw [← hstd_eq ξ]
    have hsub := (integral_sub hint_ζ hint_b).symm
    have hcongr : (∫ x, Complex.exp (-Complex.I * (inner ℝ x ξ : ℂ)) • (ζ x • Φ x) -
        Complex.exp (-Complex.I * (inner ℝ x ξ : ℂ)) • (stdBump d x • Φ x)) =
        ∫ x, Complex.exp (-Complex.I * (inner ℝ x ξ : ℂ)) • (ω x • Φ x) :=
      integral_congr_ae (Eventually.of_forall fun x ↦ by dsimp only [ω]; rw [sub_smul, smul_sub])
    rw [hcongr] at hsub; exact sub_eq_iff_eq_add.mp hsub
  rw [heq]; exact hδ_cd.add hstd_cd

/-- Rapid-decay Fourier asymptotics of a smoothly cut-off homogeneous kernel: for every
$\alpha > -d$, every smooth $\alpha$-homogeneous $\Phi : \mathbb{R}^d \setminus \{0\} \to E$,
every smooth compactly supported $\zeta$ equal to $1$ near $0$, and every $M \in \mathbb{N}$,
the cut-off Fourier integral agrees with `homogPrincipalSymbol Φ ξ` up to $O(\|\xi\|^{-M})$
for $\|\xi\| \ge 1$. -/
theorem exists_bound_norm_fourier_cutoff_sub_homogPrincipalSymbol {d : ℕ} [NeZero d]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {α : ℝ} (hα : -(d : ℝ) < α) {Φ : EuclideanSpace ℝ (Fin d) → E}
    (hΦ_smooth : ContDiffOn ℝ (⊤ : ℕ∞) Φ {(0 : EuclideanSpace ℝ (Fin d))}ᶜ)
    (hΦ_hom : ∀ (t : ℝ), 0 < t → ∀ x ≠ 0, Φ (t • x) = (t ^ α) • Φ x)
    {ζ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hζ_supp : HasCompactSupport ζ) (hζ_smooth : ContDiff ℝ (⊤ : ℕ∞) ζ)
    (hζ_one : ζ =ᶠ[nhds 0] 1) (M : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ξ : EuclideanSpace ℝ (Fin d), 1 ≤ ‖ξ‖ →
      ‖(∫ x : EuclideanSpace ℝ (Fin d),
          Complex.exp (-Complex.I * (inner ℝ x ξ : ℂ)) • (ζ x • Φ x)) -
        homogPrincipalSymbol Φ ξ‖ ≤ C * ‖ξ‖ ^ (-(M : ℝ)) := by
  obtain ⟨C, hC, hbd⟩ := exists_bound_norm_fourier_cutoff_sub_dyadicSymbolSeries hα
    hΦ_smooth hΦ_hom hζ_supp hζ_smooth hζ_one M
  refine ⟨C, hC, fun ξ hξ ↦ ?_⟩
  have hξ_ne : ξ ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le one_pos hξ)
  rw [homogPrincipalSymbol_eq_dyadicSymbolSeries hα hΦ_smooth hΦ_hom hξ_ne]
  exact hbd ξ hξ

/-- Positive homogeneity of degree $-(d + \alpha)$ of `homogPrincipalSymbol Φ` on
$\mathbb{R}^d \setminus \{0\}$. -/
theorem homogPrincipalSymbol_smul {d : ℕ} [NeZero d]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {α : ℝ} (hα : -(d : ℝ) < α) {Φ : EuclideanSpace ℝ (Fin d) → E}
    (hΦ_smooth : ContDiffOn ℝ (⊤ : ℕ∞) Φ {(0 : EuclideanSpace ℝ (Fin d))}ᶜ)
    (hΦ_hom : ∀ (t : ℝ), 0 < t → ∀ x ≠ 0, Φ (t • x) = (t ^ α) • Φ x)
    {t : ℝ} (ht : 0 < t) {ξ : EuclideanSpace ℝ (Fin d)} (hξ : ξ ≠ 0) :
    homogPrincipalSymbol Φ (t • ξ) = (t ^ (-(d : ℝ) - α)) • homogPrincipalSymbol Φ ξ := by
  rw [homogPrincipalSymbol_eq_dyadicSymbolSeries hα hΦ_smooth hΦ_hom (smul_ne_zero ht.ne' hξ),
    homogPrincipalSymbol_eq_dyadicSymbolSeries hα hΦ_smooth hΦ_hom hξ]
  exact dyadicSymbolSeries_smul hα hΦ_smooth hΦ_hom ht hξ

/-- Cutoff-independent limit characterization of `homogPrincipalSymbol Φ`: for every smooth
compactly supported $\zeta$ equal to $1$ near $0$ and every $\xi \neq 0$,
$\lim_{R \to \infty} \int_{\mathbb{R}^d} e^{-i\langle x, \xi\rangle} \zeta(R^{-1} x)\Phi(x)\,dx
= X_\infty(\xi)$. -/
theorem tendsto_fourier_cutoff_inv_smul_homogPrincipalSymbol {d : ℕ} [NeZero d]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {α : ℝ} (hα : -(d : ℝ) < α) {Φ : EuclideanSpace ℝ (Fin d) → E}
    (hΦ_smooth : ContDiffOn ℝ (⊤ : ℕ∞) Φ {(0 : EuclideanSpace ℝ (Fin d))}ᶜ)
    (hΦ_hom : ∀ (t : ℝ), 0 < t → ∀ x ≠ 0, Φ (t • x) = (t ^ α) • Φ x)
    {ζ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hζ_supp : HasCompactSupport ζ) (hζ_smooth : ContDiff ℝ (⊤ : ℕ∞) ζ)
    (hζ_one : ζ =ᶠ[nhds 0] 1)
    {ξ : EuclideanSpace ℝ (Fin d)} (hξ : ξ ≠ 0) :
    Tendsto (fun R : ℝ ↦
      ∫ x : EuclideanSpace ℝ (Fin d),
        Complex.exp (-Complex.I * (inner ℝ x ξ : ℂ)) • (ζ (R⁻¹ • x) • Φ x))
      atTop (nhds (homogPrincipalSymbol Φ ξ)) := by
  rw [homogPrincipalSymbol_eq_dyadicSymbolSeries hα hΦ_smooth hΦ_hom hξ]
  exact tendsto_fourier_cutoff_inv_smul_dyadicSymbolSeries hα hΦ_smooth hΦ_hom
    hζ_supp hζ_smooth hζ_one hξ

/-- Frequency-rescaled limit characterization of `homogPrincipalSymbol Φ`: for every smooth
compactly supported $\zeta$ equal to $1$ near $0$ and every $\xi \neq 0$,
$\lim_{t \to \infty} t^{d+\alpha} \int_{\mathbb{R}^d} e^{-i\langle x, t\xi\rangle}
\zeta(x)\Phi(x)\,dx = X_\infty(\xi)$. -/
theorem tendsto_rpow_smul_fourier_cutoff_homogPrincipalSymbol {d : ℕ} [NeZero d]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {α : ℝ} (hα : -(d : ℝ) < α) {Φ : EuclideanSpace ℝ (Fin d) → E}
    (hΦ_smooth : ContDiffOn ℝ (⊤ : ℕ∞) Φ {(0 : EuclideanSpace ℝ (Fin d))}ᶜ)
    (hΦ_hom : ∀ (t : ℝ), 0 < t → ∀ x ≠ 0, Φ (t • x) = (t ^ α) • Φ x)
    {ζ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hζ_supp : HasCompactSupport ζ) (hζ_smooth : ContDiff ℝ (⊤ : ℕ∞) ζ)
    (hζ_one : ζ =ᶠ[nhds 0] 1)
    {ξ : EuclideanSpace ℝ (Fin d)} (hξ : ξ ≠ 0) :
    Tendsto (fun t : ℝ ↦ (t ^ ((d : ℝ) + α)) •
      ∫ x : EuclideanSpace ℝ (Fin d),
        Complex.exp (-Complex.I * (inner ℝ x (t • ξ) : ℂ)) • (ζ x • Φ x))
      atTop (nhds (homogPrincipalSymbol Φ ξ)) := by
  refine (tendsto_fourier_cutoff_inv_smul_homogPrincipalSymbol hα hΦ_smooth hΦ_hom
    hζ_supp hζ_smooth hζ_one hξ).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  have hsc := fourier_cutoff_smul_homog_eq hΦ_hom ζ (inv_pos.mpr ht) ξ
  rw [inv_inv, Real.inv_rpow ht.le, ← Real.rpow_neg ht.le,
    show -(-(d : ℝ) - α) = (d : ℝ) + α by ring] at hsc
  exact hsc

/-- Smoothness of `homogPrincipalSymbol Φ` on $\mathbb{R}^d \setminus \{0\}$. -/
theorem contDiffOn_homogPrincipalSymbol {d : ℕ} [NeZero d]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {α : ℝ} (hα : -(d : ℝ) < α) {Φ : EuclideanSpace ℝ (Fin d) → E}
    (hΦ_smooth : ContDiffOn ℝ (⊤ : ℕ∞) Φ {(0 : EuclideanSpace ℝ (Fin d))}ᶜ)
    (hΦ_hom : ∀ (t : ℝ), 0 < t → ∀ x ≠ 0, Φ (t • x) = (t ^ α) • Φ x) :
    ContDiffOn ℝ (⊤ : ℕ∞) (homogPrincipalSymbol Φ) {(0 : EuclideanSpace ℝ (Fin d))}ᶜ := by
  obtain ⟨hnn_cd, _⟩ := fourier_stdBump_eq_dyadicSumNonneg hα hΦ_smooth hΦ_hom
  obtain ⟨hψ_supp, hψ_smooth⟩ := hasCompactSupport_and_contDiff_dyadicAnnulusPiece hΦ_smooth
  obtain ⟨hW_cd, hW_dec⟩ := contDiff_and_decay_fourier_of_hasCompactSupport hψ_supp hψ_smooth
  intro ξ₀ hξ₀
  have hξ₀_ne : ξ₀ ≠ 0 := hξ₀
  have hξ₀_pos : 0 < ‖ξ₀‖ := norm_pos_iff.mpr hξ₀_ne
  let r₀ : ℝ := ‖ξ₀‖ / 2
  have hr₀_pos : 0 < r₀ := half_pos hξ₀_pos
  let b : ContDiffBump ξ₀ := ⟨r₀ / 2, r₀, half_pos hr₀_pos, half_lt_self hr₀_pos⟩
  let g : ℕ → EuclideanSpace ℝ (Fin d) → E := fun k ξ ↦
    b ξ • (((2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * ((d : ℝ) + α))) •
      dyadicFourierWavelet Φ (((2 : ℝ) ^ ((k + 1 : ℕ) : ℝ)) • ξ))
  have hg_sum_cd : ContDiff ℝ (⊤ : ℕ∞) (fun ξ ↦ ∑' k : ℕ, g k ξ) := by
    refine contDiff_iff_forall_nat_le.mpr fun m _ ↦ ?_
    let N : ℕ := ⌈(d : ℝ) + α⌉₊ + m + 1
    have hN_sub : 1 ≤ (N : ℝ) - (((d : ℝ) + α) + (m : ℝ)) := by
      have := Nat.le_ceil ((d : ℝ) + α); push_cast [N]; linarith
    choose CW hCW_nn hCW_bd using fun i : ℕ ↦ hW_dec N i
    obtain ⟨Bb, hBb_nn, hBb_bd⟩ := b.hasCompactSupport.exists_bound_iteratedFDeriv b.contDiff m
    let q : ℕ → ℝ := fun j ↦ (2 : ℝ) ^ ((((d : ℝ) + α) + (j : ℝ)) - (N : ℝ))
    have hq_pos : ∀ j, 0 < q j := fun _ ↦ Real.rpow_pos_of_pos two_pos _
    have hq_lt : ∀ j ≤ m, q j < 1 := fun j hj ↦
      Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by
        have hjm : (j : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hj; linarith)
    let Ctot : ℕ → ℝ := fun j ↦
      ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * Bb * (CW (j - i) * (r₀ ^ N)⁻¹)
    refine contDiff_tsum
      (v := fun (j k : ℕ) ↦ Ctot j * (q j) ^ (k + 1))
      (fun k ↦ (b.contDiff.smul
        ((hW_cd.comp (contDiff_id.const_smul ((2 : ℝ) ^ ((k + 1 : ℕ) : ℝ)))).const_smul
          ((2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * ((d : ℝ) + α))))).of_le
        (WithTop.coe_le_coe.mpr le_top))
      (fun j hj ↦ (((summable_nat_add_iff 1).mpr
        (summable_geometric_of_lt_one (hq_pos j).le
          (hq_lt j (WithTop.coe_le_coe.mp hj)))).mul_left (Ctot j)))
      fun j k ξ hj ↦ ?_
    have hjm : j ≤ m := WithTop.coe_le_coe.mp hj
    by_cases hξ_ball : ξ ∈ Metric.closedBall ξ₀ r₀
    · have hnorm_ge : r₀ ≤ ‖ξ‖ := by
        have hd : ‖ξ - ξ₀‖ ≤ r₀ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hξ_ball
        have := norm_sub_norm_le ξ₀ (ξ₀ - ξ)
        rw [sub_sub_cancel, norm_sub_rev] at this
        linarith [show r₀ = ‖ξ₀‖ - r₀ by dsimp [r₀]; ring]
      let h_k : EuclideanSpace ℝ (Fin d) → E := fun z ↦
        ((2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * ((d : ℝ) + α))) •
          dyadicFourierWavelet Φ (((2 : ℝ) ^ ((k + 1 : ℕ) : ℝ)) • z)
      have hh_cd : ContDiff ℝ j h_k :=
        ((hW_cd.comp (contDiff_id.const_smul _)).const_smul _).of_le (mod_cast le_top)
      have hb_cd : ContDiff ℝ j b := b.contDiff.of_le (mod_cast le_top)
      have hleib := norm_iteratedFDeriv_smul_le hb_cd hh_cd ξ le_rfl
      dsimp only [g, Ctot]
      rw [Finset.sum_mul]
      refine hleib.trans (Finset.sum_le_sum fun i hi ↦ ?_)
      have hi_le : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hb_i : ‖iteratedFDeriv ℝ i b ξ‖ ≤ Bb :=
        hBb_bd i (hi_le.trans hjm) ξ
      have hc1 : ContDiff ℝ ((j - i : ℕ)) (fun z : EuclideanSpace ℝ (Fin d) ↦
          dyadicFourierWavelet Φ (((2 : ℝ) ^ ((k + 1 : ℕ) : ℝ)) • z)) :=
        (hW_cd.comp (contDiff_id.const_smul _)).of_le (WithTop.coe_le_coe.mpr le_top)
      have hder_h : ‖iteratedFDeriv ℝ (j - i) h_k ξ‖ ≤
          (CW (j - i) * (r₀ ^ N)⁻¹) * (q j) ^ (k + 1) := by
        dsimp only [h_k]
        rw [iteratedFDeriv_const_smul_apply' hc1.contDiffAt]
        have hit := congr_fun (iteratedFDeriv_comp_const_smul (i := j - i)
          ((2 : ℝ) ^ ((k + 1 : ℕ) : ℝ)) (hW_cd.of_le (WithTop.coe_le_coe.mpr le_top))) ξ
        dsimp only [dyadicFourierWavelet] at hit ⊢
        rw [hit, norm_smul, norm_smul, Real.norm_of_nonneg (by positivity),
          Real.norm_of_nonneg (by positivity)]
        have hbd := hCW_bd (j - i) (((2 : ℝ) ^ ((k + 1 : ℕ) : ℝ)) • ξ)
        rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow] at hbd
        have hr0_le : r₀ ^ N ≤ ‖ξ‖ ^ N := pow_le_pow_left₀ hr₀_pos.le hnorm_ge N
        have hpos_p : 0 < ((2 : ℝ) ^ ((k + 1 : ℕ) : ℝ)) ^ N * r₀ ^ N :=
          mul_pos (pow_pos (Real.rpow_pos_of_pos two_pos _) N) (pow_pos hr₀_pos N)
        have hW_le :
            ‖iteratedFDeriv ℝ (j - i)
              (fun z ↦ ∫ x, Complex.exp (-Complex.I * (inner ℝ x z : ℂ)) • dyadicAnnulusPiece Φ x)
              (((2 : ℝ) ^ ((k + 1 : ℕ) : ℝ)) • ξ)‖ ≤
            CW (j - i) * (r₀ ^ N)⁻¹ * (((2 : ℝ) ^ ((k + 1 : ℕ) : ℝ)) ^ N)⁻¹ := by
          rw [mul_assoc, ← mul_inv, mul_comm (r₀ ^ N), ← div_eq_mul_inv, le_div_iff₀ hpos_p,
            mul_comm]
          have h1 : (((2 : ℝ) ^ ((k + 1 : ℕ) : ℝ)) ^ N * r₀ ^ N) *
              ‖iteratedFDeriv ℝ (j - i)
                (fun z ↦ ∫ x, Complex.exp (-Complex.I * (inner ℝ x z : ℂ)) • dyadicAnnulusPiece Φ x)
                (((2 : ℝ) ^ ((k + 1 : ℕ) : ℝ)) • ξ)‖ ≤
              (((2 : ℝ) ^ ((k + 1 : ℕ) : ℝ)) ^ N * ‖ξ‖ ^ N) *
              ‖iteratedFDeriv ℝ (j - i)
                (fun z ↦ ∫ x, Complex.exp (-Complex.I * (inner ℝ x z : ℂ)) • dyadicAnnulusPiece Φ x)
                (((2 : ℝ) ^ ((k + 1 : ℕ) : ℝ)) • ξ)‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hr0_le (by positivity)) (norm_nonneg _)
          exact h1.trans (by simpa [mul_assoc] using hbd)
        have h2_le : ((2 : ℝ) ^ ((k + 1 : ℕ) : ℝ)) ^ (j - i) ≤
            ((2 : ℝ) ^ ((k + 1 : ℕ) : ℝ)) ^ j :=
          pow_le_pow_right₀ (Real.one_le_rpow one_lt_two.le (by positivity)) (Nat.sub_le j i)
        have h2_eq : (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * ((d : ℝ) + α)) *
            ((2 : ℝ) ^ ((k + 1 : ℕ) : ℝ)) ^ j *
            (((2 : ℝ) ^ ((k + 1 : ℕ) : ℝ)) ^ N)⁻¹ = (q j) ^ (k + 1) := by
          rw [← Real.rpow_natCast _ j, ← Real.rpow_natCast _ N, ← Real.rpow_mul two_pos.le,
            ← Real.rpow_mul two_pos.le, ← Real.rpow_neg two_pos.le, ← Real.rpow_add two_pos,
            ← Real.rpow_add two_pos, ← Real.rpow_natCast (q j) (k + 1)]
          dsimp only [q]; rw [← Real.rpow_mul two_pos.le]; congr 1; ring
        calc (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * ((d : ℝ) + α)) *
              (((2 : ℝ) ^ ((k + 1 : ℕ) : ℝ)) ^ (j - i) *
                ‖iteratedFDeriv ℝ (j - i)
                  (fun z ↦ ∫ x,
                    Complex.exp (-Complex.I * (inner ℝ x z : ℂ)) • dyadicAnnulusPiece Φ x)
                  (((2 : ℝ) ^ ((k + 1 : ℕ) : ℝ)) • ξ)‖)
            ≤ (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * ((d : ℝ) + α)) *
                (((2 : ℝ) ^ ((k + 1 : ℕ) : ℝ)) ^ j *
                  (CW (j - i) * (r₀ ^ N)⁻¹ * (((2 : ℝ) ^ ((k + 1 : ℕ) : ℝ)) ^ N)⁻¹)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul h2_le hW_le (norm_nonneg _) (by positivity)) (by positivity)
          _ = (CW (j - i) * (r₀ ^ N)⁻¹) *
                ((2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * ((d : ℝ) + α)) *
                  ((2 : ℝ) ^ ((k + 1 : ℕ) : ℝ)) ^ j *
                  (((2 : ℝ) ^ ((k + 1 : ℕ) : ℝ)) ^ N)⁻¹) := by ring
          _ = (CW (j - i) * (r₀ ^ N)⁻¹) * (q j) ^ (k + 1) := by rw [h2_eq]
      calc (j.choose i : ℝ) * ‖iteratedFDeriv ℝ i b ξ‖ * ‖iteratedFDeriv ℝ (j - i) h_k ξ‖
          ≤ (j.choose i : ℝ) * Bb * ((CW (j - i) * (r₀ ^ N)⁻¹) * (q j) ^ (k + 1)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hb_i (Nat.cast_nonneg _)) hder_h
              (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hBb_nn)
        _ = (j.choose i : ℝ) * Bb * (CW (j - i) * (r₀ ^ N)⁻¹) * (q j) ^ (k + 1) := by ring
    · have hnot : ξ ∉ tsupport (g k) := by
        intro hm
        have hsub : tsupport (g k) ⊆ tsupport b := tsupport_smul_subset_left _ _
        rw [b.tsupport_eq] at hsub
        exact hξ_ball (hsub hm)
      rw [image_eq_zero_of_notMem_tsupport
        (fun hm ↦ hnot (tsupport_iteratedFDeriv_subset j hm)), norm_zero]
      exact mul_nonneg (Finset.sum_nonneg fun i _ ↦
        mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hBb_nn)
          (mul_nonneg (hCW_nn _) (by positivity))) (pow_nonneg (hq_pos j).le (k + 1))
  have hloc : homogPrincipalSymbol Φ =ᶠ[nhds ξ₀]
      fun ξ ↦ dyadicSumNonneg α Φ ξ + ∑' k : ℕ, g k ξ := by
    filter_upwards [Metric.ball_mem_nhds ξ₀ (half_pos hr₀_pos)] with ξ hξ
    have hdist : ‖ξ - ξ₀‖ < r₀ / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hξ
    have hξ_ne : ξ ≠ 0 := by
      intro h0; subst h0; rw [zero_sub, norm_neg] at hdist
      linarith [show r₀ / 2 = ‖ξ₀‖ / 4 by dsimp [r₀]; ring]
    have hb1 : b ξ = 1 := b.one_of_mem_closedBall (Metric.ball_subset_closedBall hξ)
    rw [homogPrincipalSymbol_eq_dyadicSymbolSeries hα hΦ_smooth hΦ_hom hξ_ne, dyadicSymbolSeries,
      dyadicSumPos]
    congr 1; refine tsum_congr fun k ↦ ?_; simp [g, hb1]
  exact ((hnn_cd.add hg_sum_cd).contDiffAt.congr_of_eventuallyEq hloc).contDiffWithinAt

/-- Uniqueness of the $(-(d + \alpha))$-homogeneous principal Fourier symbol: any function $Y$
positively homogeneous of degree $-(d + \alpha)$ on $\mathbb{R}^d \setminus \{0\}$ matching a
cut-off Fourier integral of $\Phi$ up to $O(\|\xi\|^{-\tau'})$ for some $\tau' > d + \alpha$
coincides with `homogPrincipalSymbol Φ` on $\mathbb{R}^d \setminus \{0\}$. -/
theorem homogPrincipalSymbol_eq_of_bound {d : ℕ} [NeZero d]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {α : ℝ} (hα : -(d : ℝ) < α) {Φ : EuclideanSpace ℝ (Fin d) → E}
    (hΦ_smooth : ContDiffOn ℝ (⊤ : ℕ∞) Φ {(0 : EuclideanSpace ℝ (Fin d))}ᶜ)
    (hΦ_hom : ∀ (t : ℝ), 0 < t → ∀ x ≠ 0, Φ (t • x) = (t ^ α) • Φ x)
    {ζ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hζ_supp : HasCompactSupport ζ) (hζ_smooth : ContDiff ℝ (⊤ : ℕ∞) ζ)
    (hζ_one : ζ =ᶠ[nhds 0] 1)
    {Y : EuclideanSpace ℝ (Fin d) → E}
    (hY_hom : ∀ (t : ℝ), 0 < t → ∀ ξ ≠ 0, Y (t • ξ) = (t ^ (-(d : ℝ) - α)) • Y ξ)
    {τ' C : ℝ} (hτ' : (d : ℝ) + α < τ')
    (hY_bd : ∀ ξ : EuclideanSpace ℝ (Fin d), 1 ≤ ‖ξ‖ →
      ‖(∫ x : EuclideanSpace ℝ (Fin d),
          Complex.exp (-Complex.I * (inner ℝ x ξ : ℂ)) • (ζ x • Φ x)) - Y ξ‖ ≤
        C * ‖ξ‖ ^ (-τ'))
    {ξ : EuclideanSpace ℝ (Fin d)} (hξ : ξ ≠ 0) :
    homogPrincipalSymbol Φ ξ = Y ξ := by
  have hξ_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
  let M : ℕ := ⌈(d : ℝ) + α⌉₊ + 1
  obtain ⟨C₁, _, hbd₁⟩ := exists_bound_norm_fourier_cutoff_sub_homogPrincipalSymbol hα
    hΦ_smooth hΦ_hom hζ_supp hζ_smooth hζ_one M
  let C' : ℝ := max C 0
  have hlim0 : Tendsto (fun R : ℝ ↦
      (C₁ * ‖ξ‖ ^ (-(M : ℝ))) * R ^ (((d : ℝ) + α) - (M : ℝ)) +
        (C' * ‖ξ‖ ^ (-τ')) * R ^ (((d : ℝ) + α) - τ')) atTop (nhds 0) := by
    have h1 : Tendsto (fun R : ℝ ↦ (C₁ * ‖ξ‖ ^ (-(M : ℝ))) * R ^ (((d : ℝ) + α) - (M : ℝ)))
        atTop (nhds 0) := by
      have hexp : 0 < -(((d : ℝ) + α) - (M : ℝ)) := by
        have := Nat.le_ceil ((d : ℝ) + α); push_cast [M]; linarith
      simpa [neg_neg] using (tendsto_rpow_neg_atTop hexp).const_mul _
    have h2 : Tendsto (fun R : ℝ ↦ (C' * ‖ξ‖ ^ (-τ')) * R ^ (((d : ℝ) + α) - τ'))
        atTop (nhds 0) := by
      have hexp2 : 0 < -(((d : ℝ) + α) - τ') := by linarith
      simpa [neg_neg] using (tendsto_rpow_neg_atTop hexp2).const_mul _
    simpa using h1.add h2
  have hle : ∀ᶠ R : ℝ in atTop,
      ‖homogPrincipalSymbol Φ ξ - Y ξ‖ ≤
        (C₁ * ‖ξ‖ ^ (-(M : ℝ))) * R ^ (((d : ℝ) + α) - (M : ℝ)) +
          (C' * ‖ξ‖ ^ (-τ')) * R ^ (((d : ℝ) + α) - τ') := by
    filter_upwards [eventually_ge_atTop (max 1 ‖ξ‖⁻¹)] with R hR
    have hR_pos : 0 < R := lt_of_lt_of_le one_pos ((le_max_left _ _).trans hR)
    have hRξ_ge : 1 ≤ ‖R • ξ‖ := by
      rw [norm_smul, Real.norm_of_nonneg hR_pos.le]
      have := mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hR) hξ_pos.le
      rwa [inv_mul_cancel₀ hξ_pos.ne'] at this
    have hid : homogPrincipalSymbol Φ ξ - Y ξ =
        (R ^ ((d : ℝ) + α)) • (homogPrincipalSymbol Φ (R • ξ) - Y (R • ξ)) := by
      rw [smul_sub, homogPrincipalSymbol_smul hα hΦ_smooth hΦ_hom hR_pos hξ,
        hY_hom R hR_pos ξ hξ, smul_smul, smul_smul, ← Real.rpow_add hR_pos,
        show (d : ℝ) + α + (-(d : ℝ) - α) = 0 by ring, Real.rpow_zero, one_smul, one_smul]
    set I_R := ∫ x : EuclideanSpace ℝ (Fin d),
      Complex.exp (-Complex.I * (inner ℝ x (R • ξ) : ℂ)) • (ζ x • Φ x)
    have htri : ‖homogPrincipalSymbol Φ (R • ξ) - Y (R • ξ)‖ ≤
        C₁ * ‖R • ξ‖ ^ (-(M : ℝ)) + C' * ‖R • ξ‖ ^ (-τ') := by
      calc ‖homogPrincipalSymbol Φ (R • ξ) - Y (R • ξ)‖
          = ‖(I_R - Y (R • ξ)) - (I_R - homogPrincipalSymbol Φ (R • ξ))‖ := by abel_nf
        _ ≤ ‖I_R - Y (R • ξ)‖ + ‖I_R - homogPrincipalSymbol Φ (R • ξ)‖ := norm_sub_le _ _
        _ ≤ C' * ‖R • ξ‖ ^ (-τ') + C₁ * ‖R • ξ‖ ^ (-(M : ℝ)) :=
            add_le_add ((hY_bd _ hRξ_ge).trans
              (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))) (hbd₁ _ hRξ_ge)
        _ = C₁ * ‖R • ξ‖ ^ (-(M : ℝ)) + C' * ‖R • ξ‖ ^ (-τ') := add_comm _ _
    rw [hid, norm_smul, Real.norm_of_nonneg (by positivity)]
    calc R ^ ((d : ℝ) + α) * ‖homogPrincipalSymbol Φ (R • ξ) - Y (R • ξ)‖
        ≤ R ^ ((d : ℝ) + α) * (C₁ * ‖R • ξ‖ ^ (-(M : ℝ)) + C' * ‖R • ξ‖ ^ (-τ')) :=
          mul_le_mul_of_nonneg_left htri (by positivity)
      _ = (C₁ * ‖ξ‖ ^ (-(M : ℝ))) * R ^ (((d : ℝ) + α) - (M : ℝ)) +
            (C' * ‖ξ‖ ^ (-τ')) * R ^ (((d : ℝ) + α) - τ') := by
          rw [norm_smul, Real.norm_of_nonneg hR_pos.le,
            Real.mul_rpow hR_pos.le hξ_pos.le, Real.mul_rpow hR_pos.le hξ_pos.le,
            mul_add,
            show R ^ ((d : ℝ) + α) * (C₁ * (R ^ (-(M : ℝ)) * ‖ξ‖ ^ (-(M : ℝ)))) =
              (C₁ * ‖ξ‖ ^ (-(M : ℝ))) * (R ^ ((d : ℝ) + α) * R ^ (-(M : ℝ))) by ring,
            show R ^ ((d : ℝ) + α) * (C' * (R ^ (-τ') * ‖ξ‖ ^ (-τ'))) =
              (C' * ‖ξ‖ ^ (-τ')) * (R ^ ((d : ℝ) + α) * R ^ (-τ')) by ring,
            ← Real.rpow_add hR_pos, ← Real.rpow_add hR_pos]
          rfl
  have hnorm_zero : ‖homogPrincipalSymbol Φ ξ - Y ξ‖ ≤ 0 :=
    ge_of_tendsto hlim0 hle
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hnorm_zero)

/-- Compatibility of `homogPrincipalSymbol` with continuous $\mathbb{C}$-linear maps:
for every $L : E \toL[\mathbb{C}] F$, $L(X_\infty[\Phi](\xi)) = X_\infty[L \circ \Phi](\xi)$. -/
theorem _root_.ContinuousLinearMap.map_homogPrincipalSymbol {d : ℕ} [NeZero d]
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {α : ℝ} (hα : -(d : ℝ) < α) {Φ : EuclideanSpace ℝ (Fin d) → E}
    (hΦ_smooth : ContDiffOn ℝ (⊤ : ℕ∞) Φ {(0 : EuclideanSpace ℝ (Fin d))}ᶜ)
    (hΦ_hom : ∀ (t : ℝ), 0 < t → ∀ x ≠ 0, Φ (t • x) = (t ^ α) • Φ x)
    (L : E →L[ℂ] F) (ξ : EuclideanSpace ℝ (Fin d)) :
    L (homogPrincipalSymbol Φ ξ) = homogPrincipalSymbol (fun x ↦ L (Φ x)) ξ := by
  by_cases hξ : ξ = 0
  · subst hξ; simp
  · have hLΦ_smooth : ContDiffOn ℝ (⊤ : ℕ∞) (fun x ↦ L (Φ x))
        {(0 : EuclideanSpace ℝ (Fin d))}ᶜ :=
      (L.restrictScalars ℝ).contDiff.comp_contDiffOn hΦ_smooth
    have hLΦ_hom : ∀ (t : ℝ), 0 < t → ∀ x ≠ 0, L (Φ (t • x)) = (t ^ α) • L (Φ x) :=
      fun t ht x hx ↦ by
        rw [hΦ_hom t ht x hx, ← Complex.coe_smul, L.map_smul, Complex.coe_smul]
    have hlim1 := (L.continuous.tendsto _).comp
      (tendsto_fourier_cutoff_inv_smul_homogPrincipalSymbol hα hΦ_smooth hΦ_hom
        (stdBump d).hasCompactSupport (stdBump d).contDiff (stdBump d).eventuallyEq_one hξ)
    have hlim2 := tendsto_fourier_cutoff_inv_smul_homogPrincipalSymbol hα hLΦ_smooth hLΦ_hom
      (stdBump d).hasCompactSupport (stdBump d).contDiff (stdBump d).eventuallyEq_one hξ
    refine tendsto_nhds_unique hlim1 (hlim2.congr' ?_)
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    dsimp only [Function.comp]
    have hint := integrable_fourier_cutoff_smul_homog hα hΦ_smooth.continuousOn hΦ_hom
      (ζ := fun x ↦ stdBump d (R⁻¹ • x))
      ((stdBump d).hasCompactSupport.comp_homeomorph
        (Homeomorph.smul (Units.mk0 R⁻¹ (inv_ne_zero hR.ne'))))
      ((stdBump d).continuous.comp (continuous_id.const_smul R⁻¹)) ξ
    rw [← L.integral_comp_comm hint]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only [Function.comp]
    rw [L.map_smul, ← Complex.coe_smul (stdBump d (R⁻¹ • x)) (Φ x), L.map_smul,
      Complex.coe_smul]

end PrincipalSymbol

end MeasureTheory
