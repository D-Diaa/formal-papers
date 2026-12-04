module

public import PaperLib.Analysis.FractionalCalculus.PsiHilfer.HilferDerivative
public import PaperLib.Analysis.SpecialFunctions.MittagLeffler

import PaperLib.Analysis.FractionalCalculus.PsiHilfer.Gronwall
import PaperLib.Analysis.FractionalCalculus.PsiHilfer.RegularizedDerivative

/-!
# Linear Constant-Coefficient $\Psi$-Hilfer Fractional Cauchy Problems

Develops the Mittag–Leffler variation-of-constants solution theory for linear constant-coefficient
$\Psi$-Hilfer fractional Cauchy problems on general real Banach spaces $E$:
$$
  {}^H D_{a^+}^{\alpha, \beta; \Psi} y(t) - \eta \bullet y(t) = g(t), \quad
  \lim_{s \to a^+} \widetilde{I}_{a^+}^{1 - \gamma; \Psi} y(s) = y_a,
$$
where $0 < \alpha < 1$, $0 \le \beta \le 1$, $\gamma = \alpha + \beta(1 - \alpha)$, $\eta \in
\mathbb{R}$, and $\Psi$ satisfies `PaperLib.MeasureTheory.IsPsiScale`.

## Main declarations

- `PaperLib.MeasureTheory.psiHilferLinearCauchySol`: the Mittag–Leffler variation-of-constants
  solution operator for linear constant-coefficient $\Psi$-Hilfer Cauchy problems.
- `PaperLib.MeasureTheory.psiMittagLefflerIntegral_eq_tsum`,
  `PaperLib.MeasureTheory.memPsiWeightedContinuousOn_psiMittagLefflerIntegral`,
  `PaperLib.MeasureTheory.memPsiWeightedContinuousOn_psiHilferLinearCauchySol`:
  Neumann series expansion and weighted regularity on $C_{\omega; \Psi}([a, b]; E)$.
- `PaperLib.MeasureTheory.psiRiemannLiouvilleIntegral_sub_rpow_mul_mittagLeffler`,
  `PaperLib.MeasureTheory.psiRiemannLiouvilleIntegral_psiHilferLinearCauchySol`:
  exact $\Psi$-Riemann–Liouville fractional-integral evaluation of any order $\mu > 0$.
- `PaperLib.MeasureTheory.isPsiHilferVolterraSolution_psiHilferLinearCauchySol`,
  `PaperLib.MeasureTheory.unitalPsiRiemannLiouvilleIntegral_psiHilferLinearCauchySol`,
  `PaperLib.MeasureTheory.eqOn_psiHilferLinearCauchySol_of_isPsiHilferVolterraSolution`,
  `PaperLib.MeasureTheory.eqOn_psiHilferLinearCauchySol_of_isPsiHilferCauchySolution`:
  existence and uniqueness for Volterra, regularized, and classical $\Psi$-Hilfer Cauchy problems,
  and exact boundary/initial evaluation of $\widetilde{I}_{a^+}^{1 - \gamma; \Psi} y(t)$.
-/

public section

open Filter _root_.MeasureTheory Set
open scoped Topology Interval

namespace PaperLib.MeasureTheory

section LinearCauchy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Mittag–Leffler variation-of-constants solution operator for the linear constant-coefficient
$\Psi$-Hilfer Cauchy problem
${}^H D_{a^+}^{\alpha, \beta; \Psi} y(t) - \eta \bullet y(t) = g(t)$ with initial value $y_a$:
$$
  y(t) = (\Psi(t) - \Psi(a))^{\gamma - 1} E_{\alpha, \gamma}(\eta (\Psi(t) - \Psi(a))^\alpha)
    \bullet y_a
  + \int_{(a, t)} \Psi'(s) (\Psi(t) - \Psi(s))^{\alpha - 1}
    E_{\alpha, \alpha}(\eta (\Psi(t) - \Psi(s))^\alpha) \bullet g(s)\,\mathrm{d}s.
$$ -/
noncomputable def psiHilferLinearCauchySol (Ψ : ℝ → ℝ) (α β η a : ℝ) (y_a : E) (g : ℝ → E)
    (t : ℝ) : E :=
  ((Ψ t - Ψ a) ^ (hilferParam α β - 1) *
      Real.mittagLeffler α (hilferParam α β) (η * (Ψ t - Ψ a) ^ α)) • y_a +
    ∫ s in Ioo a t,
      (deriv Ψ s * (Ψ t - Ψ s) ^ (α - 1) *
        Real.mittagLeffler α α (η * (Ψ t - Ψ s) ^ α)) • g s

omit [CompleteSpace E] in
/-- Definitional unfolding of `PaperLib.MeasureTheory.psiHilferLinearCauchySol`. -/
lemma psiHilferLinearCauchySol_def (Ψ : ℝ → ℝ) (α β η a : ℝ) (y_a : E) (g : ℝ → E) (t : ℝ) :
    psiHilferLinearCauchySol Ψ α β η a y_a g t =
      ((Ψ t - Ψ a) ^ (hilferParam α β - 1) *
          Real.mittagLeffler α (hilferParam α β) (η * (Ψ t - Ψ a) ^ α)) • y_a +
        ∫ s in Ioo a t,
          (deriv Ψ s * (Ψ t - Ψ s) ^ (α - 1) *
            Real.mittagLeffler α α (η * (Ψ t - Ψ s) ^ α)) • g s := by
  rfl

private lemma summable_real_pow_div_gamma {α β R : ℝ} (hα : 0 < α) (hβ : 0 < β) (hR : 0 ≤ R) :
    Summable fun k : ℕ ↦ R ^ k / Real.Gamma (α * (k : ℝ) + β) := by
  have hc := Complex.summable_pow_div_norm_Gamma (α := (α : ℂ)) (by simpa using hα) (β := (β : ℂ))
    hR
  refine hc.congr fun k ↦ ?_
  have hpos : 0 < α * (k : ℝ) + β := by positivity
  have hcast : (α : ℂ) * (k : ℂ) + (β : ℂ) = ((α * (k : ℝ) + β : ℝ) : ℂ) := by push_cast; ring
  rw [hcast, Complex.Gamma_ofReal, Complex.norm_real, Real.norm_of_nonneg
    (Real.Gamma_pos_of_pos hpos).le]

omit [CompleteSpace E] in
private lemma memPsiWeightedContinuousOn_norm {Ψ : ℝ → ℝ} {ω a b : ℝ} {g : ℝ → E}
    (hΨ : IsPsiScale Ψ a b) (hg : MemPsiWeightedContinuousOn Ψ ω a b g) :
    MemPsiWeightedContinuousOn Ψ ω a b (fun s ↦ ‖g s‖) := by
  obtain ⟨G, hG_cont, hGf⟩ := memPsiWeightedContinuousOn_iff.mp hg
  refine memPsiWeightedContinuousOn_iff.mpr ⟨fun s ↦ ‖G s‖, hG_cont.norm, fun s hs ↦ ?_⟩
  have hs_pos : 0 < Ψ s - Ψ a :=
    sub_pos.mpr (hΨ.strictMonoOn ⟨le_rfl, hΨ.lt.le⟩ (Ioc_subset_Icc_self hs) hs.1)
  dsimp only
  rw [hGf s hs, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hs_pos.le _), smul_eq_mul]

omit [CompleteSpace E] in
private lemma psiRiemannLiouvilleIntegral_norm_le_bound {Ψ : ℝ → ℝ} {μ ω a b t : ℝ} {g : ℝ → E}
    (hΨ : IsPsiScale Ψ a b) (hμ : 0 < μ) (hω : ω < 1)
    (hg : MemPsiWeightedContinuousOn Ψ ω a b g) (ht : t ∈ Ioc a b) :
    psiRiemannLiouvilleIntegral Ψ μ a (fun s ↦ ‖g s‖) t ≤
      Real.Gamma (1 - ω) / Real.Gamma (1 - ω + μ) * (Ψ t - Ψ a) ^ (μ - ω) *
        psiWeightedContinuousNorm Ψ ω a b g := by
  have hnorm_mem := memPsiWeightedContinuousOn_norm hΨ hg
  have hC : ∀ s ∈ Ioo a t, ‖g s‖ ≤
      psiWeightedContinuousNorm Ψ ω a b g * (Ψ s - Ψ a) ^ ((1 - ω) - 1) := by
    intro s hs
    have hs_oc : s ∈ Ioc a b := ⟨hs.1, hs.2.le.trans ht.2⟩
    have hs_pos : 0 < Ψ s - Ψ a :=
      sub_pos.mpr (hΨ.strictMonoOn ⟨le_rfl, hΨ.lt.le⟩ (Ioc_subset_Icc_self hs_oc) hs.1)
    have hbd := norm_psi_rpow_smul_le_psiWeightedContinuousNorm hΨ hg hs_oc
    rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hs_pos.le _)] at hbd
    have hpow : (Ψ s - Ψ a) ^ ω * (Ψ s - Ψ a) ^ ((1 - ω) - 1) = 1 := by
      rw [← Real.rpow_add hs_pos, show ω + (1 - ω - 1) = 0 by ring, Real.rpow_zero]
    have h1 := mul_le_mul_of_nonneg_right hbd (Real.rpow_nonneg hs_pos.le ((1 - ω) - 1))
    calc ‖g s‖ = ((Ψ s - Ψ a) ^ ω * (Ψ s - Ψ a) ^ ((1 - ω) - 1)) * ‖g s‖ := by rw [hpow, one_mul]
      _ = ((Ψ s - Ψ a) ^ ω * ‖g s‖) * (Ψ s - Ψ a) ^ ((1 - ω) - 1) := by ring
      _ ≤ psiWeightedContinuousNorm Ψ ω a b g * (Ψ s - Ψ a) ^ ((1 - ω) - 1) := h1
  have hrpow_mem : MemPsiWeightedContinuousOn Ψ ω a b
      (fun s ↦ psiWeightedContinuousNorm Ψ ω a b g * (Ψ s - Ψ a) ^ ((1 - ω) - 1)) := by
    have h1 := memPsiWeightedContinuousOn_sub_rpow_smul (γ := ω) (δ := 1 - ω) hΨ (by linarith)
      (psiWeightedContinuousNorm Ψ ω a b g)
    exact h1.congr fun s _ ↦ by dsimp only; rw [smul_eq_mul, mul_comm]
  have hmono := psiRiemannLiouvilleIntegral_mono_on hΨ hμ (Ioc_subset_Icc_self ht)
    (psiRiemannLiouvilleIntegrable_of_memPsiWeightedContinuousOn hΨ hμ hω hnorm_mem
      (Ioc_subset_Icc_self ht))
    (psiRiemannLiouvilleIntegrable_of_memPsiWeightedContinuousOn hΨ hμ hω hrpow_mem
      (Ioc_subset_Icc_self ht))
    hC
  have hpr := psiRiemannLiouvilleIntegral_sub_rpow hΨ hμ (sub_pos.mpr hω) ht
  have heval : psiRiemannLiouvilleIntegral Ψ μ a
      (fun s ↦ psiWeightedContinuousNorm Ψ ω a b g * (Ψ s - Ψ a) ^ ((1 - ω) - 1)) t =
      Real.Gamma (1 - ω) / Real.Gamma (1 - ω + μ) * (Ψ t - Ψ a) ^ (μ - ω) *
        psiWeightedContinuousNorm Ψ ω a b g := by
    rw [show (fun s ↦ psiWeightedContinuousNorm Ψ ω a b g * (Ψ s - Ψ a) ^ ((1 - ω) - 1)) =
        fun s ↦ psiWeightedContinuousNorm Ψ ω a b g • (Ψ s - Ψ a) ^ ((1 - ω) - 1) from rfl,
      psiRiemannLiouvilleIntegral_const_smul, smul_eq_mul, hpr,
      show μ + (1 - ω) = 1 - ω + μ by ring, show 1 - ω + μ - 1 = μ - ω by ring]
    ring
  exact hmono.trans_eq heval

omit [CompleteSpace E] in
/-- **Neumann series expansion of the $\Psi$-Mittag–Leffler convolution integral**: for any
$\alpha > 0$, $\mu > 0$, $\eta \in \mathbb{R}$, $\omega < 1$, $g \in C_{\omega; \Psi}([a, b]; E)$,
and $t \in (a, b]$,
$$
  \int_{(a, t)} \Psi'(s) (\Psi(t) - \Psi(s))^{\mu - 1}
    E_{\alpha, \mu}(\eta (\Psi(t) - \Psi(s))^\alpha) \bullet g(s)\,\mathrm{d}s
  = \sum_{k = 0}^\infty \eta^k \bullet (I_{a^+}^{\mu + k\alpha; \Psi} g)(t).
$$ -/
theorem psiMittagLefflerIntegral_eq_tsum
    {Ψ : ℝ → ℝ} {α μ η ω a b t : ℝ} {g : ℝ → E}
    (hΨ : IsPsiScale Ψ a b) (hα₀ : 0 < α) (hμ₀ : 0 < μ) (hω : ω < 1)
    (hg : MemPsiWeightedContinuousOn Ψ ω a b g) (ht : t ∈ Ioc a b) :
    (∫ s in Ioo a t,
        (deriv Ψ s * (Ψ t - Ψ s) ^ (μ - 1) *
          Real.mittagLeffler α μ (η * (Ψ t - Ψ s) ^ α)) • g s) =
      ∑' k : ℕ, η ^ k • psiRiemannLiouvilleIntegral Ψ (μ + (k : ℝ) * α) a g t := by
  let F : ℕ → ℝ → E := fun k s ↦
    η ^ k • ((deriv Ψ s * (Ψ t - Ψ s) ^ (μ + (k : ℝ) * α - 1) /
      Real.Gamma (μ + (k : ℝ) * α)) • g s)
  have hF_int : ∀ k : ℕ, Integrable (F k) (volume.restrict (Ioo a t)) := fun k ↦ by
    have hk : 0 < μ + (k : ℝ) * α := by positivity
    exact (psiRiemannLiouvilleIntegrable_iff.mp
      (psiRiemannLiouvilleIntegrable_of_memPsiWeightedContinuousOn hΨ hk hω hg
        (Ioc_subset_Icc_self ht))).smul (η ^ k)
  have hF_norm_eq : ∀ k : ℕ,
      ∫ s in Ioo a t, ‖F k s‖ =
        |η| ^ k * psiRiemannLiouvilleIntegral Ψ (μ + (k : ℝ) * α) a (fun s ↦ ‖g s‖) t := by
    intro k
    have hk : 0 < μ + (k : ℝ) * α := by positivity
    rw [psiRiemannLiouvilleIntegral_def, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    have hs_cc : s ∈ Icc a b := ⟨hs.1.le, hs.2.le.trans ht.2⟩
    have hker : 0 ≤ deriv Ψ s * (Ψ t - Ψ s) ^ (μ + (k : ℝ) * α - 1) /
        Real.Gamma (μ + (k : ℝ) * α) :=
      div_nonneg (mul_nonneg (hΨ.deriv_pos s hs_cc).le
        (Real.rpow_nonneg (sub_pos.mpr (hΨ.strictMonoOn hs_cc (Ioc_subset_Icc_self ht) hs.2)).le _))
        (Real.Gamma_pos_of_pos hk).le
    dsimp only [F]
    rw [norm_smul, norm_smul, Real.norm_eq_abs, abs_pow, Real.norm_of_nonneg hker, smul_eq_mul]
  have hF_sum : Summable fun k : ℕ ↦ ∫ s in Ioo a t, ‖F k s‖ := by
    have ht_pos : 0 < Ψ t - Ψ a :=
      sub_pos.mpr (hΨ.strictMonoOn ⟨le_rfl, hΨ.lt.le⟩ (Ioc_subset_Icc_self ht) ht.1)
    have hbase := (summable_real_pow_div_gamma hα₀ (by linarith : 0 < 1 - ω + μ)
      (mul_nonneg (abs_nonneg η) (Real.rpow_nonneg ht_pos.le α))).mul_left
      (Real.Gamma (1 - ω) * (Ψ t - Ψ a) ^ (μ - ω) * psiWeightedContinuousNorm Ψ ω a b g)
    refine Summable.of_nonneg_of_le (fun k ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      hbase
    rw [hF_norm_eq k]
    have hk : 0 < μ + (k : ℝ) * α := by positivity
    have hbd := psiRiemannLiouvilleIntegral_norm_le_bound hΨ hk hω hg ht
    have hpow : (Ψ t - Ψ a) ^ (μ + (k : ℝ) * α - ω) =
        (Ψ t - Ψ a) ^ (μ - ω) * ((Ψ t - Ψ a) ^ α) ^ k := by
      rw [← Real.rpow_natCast ((Ψ t - Ψ a) ^ α) k, ← Real.rpow_mul ht_pos.le,
        ← Real.rpow_add ht_pos, show μ - ω + α * (k : ℝ) = μ + (k : ℝ) * α - ω by ring]
    calc |η| ^ k * psiRiemannLiouvilleIntegral Ψ (μ + (k : ℝ) * α) a (fun s ↦ ‖g s‖) t
        ≤ |η| ^ k * (Real.Gamma (1 - ω) / Real.Gamma (1 - ω + (μ + (k : ℝ) * α)) *
            (Ψ t - Ψ a) ^ (μ + (k : ℝ) * α - ω) * psiWeightedContinuousNorm Ψ ω a b g) :=
          mul_le_mul_of_nonneg_left hbd (pow_nonneg (abs_nonneg η) k)
      _ = Real.Gamma (1 - ω) * (Ψ t - Ψ a) ^ (μ - ω) * psiWeightedContinuousNorm Ψ ω a b g *
            ((|η| * (Ψ t - Ψ a) ^ α) ^ k / Real.Gamma (α * (k : ℝ) + (1 - ω + μ))) := by
          rw [hpow, mul_pow, show 1 - ω + (μ + (k : ℝ) * α) = α * (k : ℝ) + (1 - ω + μ) by ring]
          ring
  have hts := integral_tsum_of_summable_integral_norm hF_int hF_sum
  have hlhs : (∑' k : ℕ, ∫ s in Ioo a t, F k s) =
      ∑' k : ℕ, η ^ k • psiRiemannLiouvilleIntegral Ψ (μ + (k : ℝ) * α) a g t := by
    congr 1; ext k
    dsimp only [F]
    rw [integral_smul, psiRiemannLiouvilleIntegral_def]
  rw [← hlhs, hts]
  refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
  have hpos : 0 < Ψ t - Ψ s :=
    sub_pos.mpr (hΨ.strictMonoOn ⟨hs.1.le, hs.2.le.trans ht.2⟩ (Ioc_subset_Icc_self ht) hs.2)
  have hML := Real.hasSum_mittagLeffler hα₀ μ (η * (Ψ t - Ψ s) ^ α)
  have h1 := ((hML.mul_left (deriv Ψ s * (Ψ t - Ψ s) ^ (μ - 1))).smul_const (g s)).tsum_eq
  rw [← h1]
  congr 1; ext k
  dsimp only [F]
  rw [smul_smul, mul_pow, ← Real.rpow_natCast ((Ψ t - Ψ s) ^ α) k, ← Real.rpow_mul hpos.le,
    show α * (k : ℝ) + μ = μ + (k : ℝ) * α by ring]
  congr 1
  have hpow : (Ψ t - Ψ s) ^ (μ - 1) * (Ψ t - Ψ s) ^ (α * (k : ℝ)) =
      (Ψ t - Ψ s) ^ (μ + (k : ℝ) * α - 1) := by
    rw [← Real.rpow_add hpos, show μ - 1 + α * (k : ℝ) = μ + (k : ℝ) * α - 1 by ring]
  calc deriv Ψ s * (Ψ t - Ψ s) ^ (μ - 1) *
        (η ^ k * (Ψ t - Ψ s) ^ (α * (k : ℝ)) / Real.Gamma (μ + (k : ℝ) * α))
      = η ^ k * (deriv Ψ s * ((Ψ t - Ψ s) ^ (μ - 1) * (Ψ t - Ψ s) ^ (α * (k : ℝ))) /
          Real.Gamma (μ + (k : ℝ) * α)) := by ring
    _ = η ^ k * (deriv Ψ s * (Ψ t - Ψ s) ^ (μ + (k : ℝ) * α - 1) /
          Real.Gamma (μ + (k : ℝ) * α)) := by rw [hpow]

private lemma summable_psiMittagLeffler_term
    {Ψ : ℝ → ℝ} {α μ η ω a b t : ℝ} {g : ℝ → E}
    (hΨ : IsPsiScale Ψ a b) (hα₀ : 0 < α) (hμ₀ : 0 < μ) (hω : ω < 1)
    (hg : MemPsiWeightedContinuousOn Ψ ω a b g) (ht : t ∈ Ioc a b) :
    Summable fun k : ℕ ↦ η ^ k • psiRiemannLiouvilleIntegral Ψ (μ + (k : ℝ) * α) a g t := by
  have ht_pos : 0 < Ψ t - Ψ a :=
    sub_pos.mpr (hΨ.strictMonoOn ⟨le_rfl, hΨ.lt.le⟩ (Ioc_subset_Icc_self ht) ht.1)
  have hbase := (summable_real_pow_div_gamma hα₀ (by linarith : 0 < 1 - ω + μ)
    (mul_nonneg (abs_nonneg η) (Real.rpow_nonneg ht_pos.le α))).mul_left
    (Real.Gamma (1 - ω) * (Ψ t - Ψ a) ^ (μ - ω) * psiWeightedContinuousNorm Ψ ω a b g)
  refine Summable.of_norm_bounded hbase fun k ↦ ?_
  have hk : 0 < μ + (k : ℝ) * α := by positivity
  have hnb := norm_psiRiemannLiouvilleIntegral_le hΨ hk (Ioc_subset_Icc_self ht)
    (psiRiemannLiouvilleIntegrable_of_memPsiWeightedContinuousOn hΨ hk hω hg
      (Ioc_subset_Icc_self ht))
  have hbd := psiRiemannLiouvilleIntegral_norm_le_bound hΨ hk hω hg ht
  have hpow : (Ψ t - Ψ a) ^ (μ + (k : ℝ) * α - ω) =
      (Ψ t - Ψ a) ^ (μ - ω) * ((Ψ t - Ψ a) ^ α) ^ k := by
    rw [← Real.rpow_natCast ((Ψ t - Ψ a) ^ α) k, ← Real.rpow_mul ht_pos.le,
      ← Real.rpow_add ht_pos, show μ - ω + α * (k : ℝ) = μ + (k : ℝ) * α - ω by ring]
  rw [norm_smul, Real.norm_eq_abs, abs_pow]
  calc |η| ^ k * ‖psiRiemannLiouvilleIntegral Ψ (μ + (k : ℝ) * α) a g t‖
      ≤ |η| ^ k * (Real.Gamma (1 - ω) / Real.Gamma (1 - ω + (μ + (k : ℝ) * α)) *
          (Ψ t - Ψ a) ^ (μ + (k : ℝ) * α - ω) * psiWeightedContinuousNorm Ψ ω a b g) :=
        mul_le_mul_of_nonneg_left (hnb.trans hbd) (pow_nonneg (abs_nonneg η) k)
    _ = Real.Gamma (1 - ω) * (Ψ t - Ψ a) ^ (μ - ω) * psiWeightedContinuousNorm Ψ ω a b g *
          ((|η| * (Ψ t - Ψ a) ^ α) ^ k / Real.Gamma (α * (k : ℝ) + (1 - ω + μ))) := by
        rw [hpow, mul_pow, show 1 - ω + (μ + (k : ℝ) * α) = α * (k : ℝ) + (1 - ω + μ) by ring]
        ring

/-- Weighted regularity of the $\Psi$-Mittag–Leffler convolution integral: for $\alpha > 0$,
$\mu > 0$, $\omega < 1$, and $g \in C_{\omega; \Psi}([a, b]; E)$, the convolution integral belongs
to $C_{\omega; \Psi}([a, b]; E)$. -/
theorem memPsiWeightedContinuousOn_psiMittagLefflerIntegral
    {Ψ : ℝ → ℝ} {α μ η ω a b : ℝ} {g : ℝ → E}
    (hΨ : IsPsiScale Ψ a b) (hα₀ : 0 < α) (hμ₀ : 0 < μ) (hω : ω < 1)
    (hg : MemPsiWeightedContinuousOn Ψ ω a b g) :
    MemPsiWeightedContinuousOn Ψ ω a b
      (fun t ↦ ∫ s in Ioo a t,
        (deriv Ψ s * (Ψ t - Ψ s) ^ (μ - 1) *
          Real.mittagLeffler α μ (η * (Ψ t - Ψ s) ^ α)) • g s) := by
  let term : ℕ → ℝ → E := fun k t ↦ η ^ k • psiRiemannLiouvilleIntegral Ψ (μ + (k : ℝ) * α) a g t
  let S : ℕ → ℝ → E := fun N t ↦ ∑ k ∈ Finset.range N, term k t
  have hterm_mem : ∀ k, MemPsiWeightedContinuousOn Ψ ω a b (term k) := fun k ↦
    (memPsiWeightedContinuousOn_psiRiemannLiouvilleIntegral hΨ (by positivity) hω hg).smul (η ^ k)
  have hS_mem : ∀ N, MemPsiWeightedContinuousOn Ψ ω a b (S N) := by
    intro N; induction N with
    | zero => simpa [S] using MemPsiWeightedContinuousOn.zero_fun (E := E) Ψ ω a b
    | succ N ih =>
      have : S (N + 1) = fun t ↦ S N t + term N t := by
        ext t; simp [S, Finset.sum_range_succ]
      rw [this]; exact ih.add (hterm_mem N)
  have hB : 0 < Ψ b - Ψ a := sub_pos.mpr hΨ.map_lt
  let M_k : ℕ → ℝ := fun k ↦
    Real.Gamma (1 - ω) * (Ψ b - Ψ a) ^ μ * psiWeightedContinuousNorm Ψ ω a b g *
      ((|η| * (Ψ b - Ψ a) ^ α) ^ k / Real.Gamma (α * (k : ℝ) + (1 - ω + μ)))
  have hM_sum : Summable M_k :=
    (summable_real_pow_div_gamma hα₀ (by linarith : 0 < 1 - ω + μ)
      (mul_nonneg (abs_nonneg η) (Real.rpow_nonneg hB.le α))).mul_left _
  have hterm_norm : ∀ k, psiWeightedContinuousNorm Ψ ω a b (term k) ≤ M_k k := by
    intro k
    have hk : 0 < μ + (k : ℝ) * α := by positivity
    have hM_nn : 0 ≤ M_k k :=
      mul_nonneg (mul_nonneg (mul_nonneg (Real.Gamma_pos_of_pos (sub_pos.mpr hω)).le
        (Real.rpow_nonneg hB.le μ)) (psiWeightedContinuousNorm_nonneg Ψ ω a b g))
        (div_nonneg (pow_nonneg (mul_nonneg (abs_nonneg η) (Real.rpow_nonneg hB.le α)) k)
          (Real.Gamma_pos_of_pos (by positivity)).le)
    rw [psiWeightedContinuousNorm_le_iff hΨ (hterm_mem k) hM_nn]
    intro t ht
    have hbd := norm_psi_rpow_smul_le_psiWeightedContinuousNorm hΨ
      (memPsiWeightedContinuousOn_psiRiemannLiouvilleIntegral hΨ hk hω hg) ht
    have hle := psiWeightedContinuousNorm_psiRiemannLiouvilleIntegral_le hΨ hk hω hg
    have hpow : (Ψ b - Ψ a) ^ (μ + (k : ℝ) * α) =
        (Ψ b - Ψ a) ^ μ * ((Ψ b - Ψ a) ^ α) ^ k := by
      rw [← Real.rpow_natCast ((Ψ b - Ψ a) ^ α) k, ← Real.rpow_mul hB.le,
        ← Real.rpow_add hB, show μ + α * (k : ℝ) = μ + (k : ℝ) * α by ring]
    dsimp only [term]
    rw [smul_comm, norm_smul, Real.norm_eq_abs, abs_pow]
    calc |η| ^ k * ‖(Ψ t - Ψ a) ^ ω • psiRiemannLiouvilleIntegral Ψ (μ + (k : ℝ) * α) a g t‖
        ≤ |η| ^ k * (Real.Gamma (1 - ω) / Real.Gamma (1 - ω + (μ + (k : ℝ) * α)) *
            (Ψ b - Ψ a) ^ (μ + (k : ℝ) * α) * psiWeightedContinuousNorm Ψ ω a b g) :=
          mul_le_mul_of_nonneg_left (hbd.trans hle) (pow_nonneg (abs_nonneg η) k)
      _ = M_k k := by
          dsimp only [M_k]
          rw [hpow, mul_pow, show 1 - ω + (μ + (k : ℝ) * α) = α * (k : ℝ) + (1 - ω + μ) by ring]
          ring
  have hS_cauchy : ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N,
      psiWeightedContinuousNorm Ψ ω a b (fun t ↦ S m t - S n t) < ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hM_sum.hasSum.tendsto_sum_nat.cauchySeq ε hε
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hmem_finset : ∀ s : Finset ℕ,
        MemPsiWeightedContinuousOn Ψ ω a b (fun t ↦ ∑ k ∈ s, term k t) := by
      classical
      intro s; induction s using Finset.induction with
      | empty => simpa using MemPsiWeightedContinuousOn.zero_fun (E := E) Ψ ω a b
      | @insert x sx hx ihx => simpa [Finset.sum_insert hx] using (hterm_mem x).add ihx
    have hstep : ∀ p q, p ≤ q →
        psiWeightedContinuousNorm Ψ ω a b (fun t ↦ S q t - S p t) ≤
          ∑ k ∈ Finset.Ico p q, M_k k := by
      intro p q hpq
      have hdiff : (fun t ↦ S q t - S p t) = fun t ↦ ∑ k ∈ Finset.Ico p q, term k t := by
        ext t; simp only [S, Finset.sum_Ico_eq_sub _ hpq]
      rw [hdiff]
      have hsum_le : ∀ s : Finset ℕ,
          psiWeightedContinuousNorm Ψ ω a b (fun t ↦ ∑ k ∈ s, term k t) ≤
            ∑ k ∈ s, psiWeightedContinuousNorm Ψ ω a b (term k) := by
        classical
        intro s; induction s using Finset.induction with
        | empty =>
          have h0 : psiWeightedContinuousNorm Ψ ω a b (fun _ ↦ (0 : E)) = 0 := by
            rw [psiWeightedContinuousNorm_eq_comp_invFun hΨ]
            exact weightedContinuousNorm_zero_fun _ _ _
          simpa using h0.le
        | @insert a' s' ha' ih =>
          have h1 := psiWeightedContinuousNorm_add_le hΨ (hterm_mem a') (hmem_finset s')
          have h2 : psiWeightedContinuousNorm Ψ ω a b (fun t ↦ ∑ k ∈ insert a' s', term k t) ≤
              psiWeightedContinuousNorm Ψ ω a b (term a') +
                psiWeightedContinuousNorm Ψ ω a b (fun t ↦ ∑ k ∈ s', term k t) := by
            simpa [Finset.sum_insert ha'] using h1
          rw [Finset.sum_insert ha']
          exact h2.trans (by gcongr)
      exact (hsum_le _).trans (Finset.sum_le_sum fun k _ ↦ hterm_norm k)
    have hdist : ∀ p q, N ≤ p → p ≤ q → ∑ k ∈ Finset.Ico p q, M_k k < ε := by
      intro p q hp hpq
      have hnn : 0 ≤ ∑ k ∈ Finset.Ico p q, M_k k := Finset.sum_nonneg fun k _ ↦
        (psiWeightedContinuousNorm_nonneg Ψ ω a b (term k)).trans (hterm_norm k)
      have hd := hN q (hp.trans hpq) p hp
      rw [Real.dist_eq, ← Finset.sum_Ico_eq_sub _ hpq, abs_of_nonneg hnn] at hd
      exact hd
    rcases le_total n m with hnm | hmn
    · exact (hstep n m hnm).trans_lt (hdist n m hn hnm)
    · have hcomm : psiWeightedContinuousNorm Ψ ω a b (fun t ↦ S m t - S n t) =
          psiWeightedContinuousNorm Ψ ω a b (fun t ↦ S n t - S m t) := by
        rw [psiWeightedContinuousNorm_eq_comp_invFun hΨ,
          psiWeightedContinuousNorm_eq_comp_invFun hΨ]
        exact weightedContinuousNorm_sub_comm _ _ _ _ _
      rw [hcomm]
      exact (hstep m n hmn).trans_lt (hdist m n hm hmn)
  obtain ⟨f_lim, hf_lim, htend⟩ :=
    exists_memPsiWeightedContinuousOn_tendsto_of_cauchy hΨ hS_mem hS_cauchy
  refine hf_lim.congr fun t ht ↦ ?_
  rw [psiMittagLefflerIntegral_eq_tsum hΨ hα₀ hμ₀ hω hg ht]
  have ht_pos : 0 < Ψ t - Ψ a :=
    sub_pos.mpr (hΨ.strictMonoOn ⟨le_rfl, hΨ.lt.le⟩ (Ioc_subset_Icc_self ht) ht.1)
  have hpos_rpow : 0 < (Ψ t - Ψ a) ^ ω := Real.rpow_pos_of_pos ht_pos ω
  have hpt_lim : Tendsto (fun N ↦ S N t) atTop (𝓝 (f_lim t)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_)
      (by simpa using htend.const_mul ((Ψ t - Ψ a) ^ ω)⁻¹)
    have hbd := norm_psi_rpow_smul_le_psiWeightedContinuousNorm hΨ ((hS_mem N).sub hf_lim) ht
    rw [norm_smul, Real.norm_of_nonneg hpos_rpow.le] at hbd
    exact (le_inv_mul_iff₀ hpos_rpow).mpr hbd
  have hsum_t := summable_psiMittagLeffler_term (η := η) hΨ hα₀ hμ₀ hω hg ht
  exact tendsto_nhds_unique hpt_lim hsum_t.hasSum.tendsto_sum_nat

/-- Weighted regularity of `psiHilferLinearCauchySol`: for $g \in C_{\omega; \Psi}([a, b]; E)$ with
$\omega < 1$, `psiHilferLinearCauchySol` lies in $C_{\max(1 - \gamma, \omega); \Psi}([a, b]; E)$
(and in particular in $C_{1 - \gamma; \Psi}([a, b]; E)$ when $g \in C_{1 - \gamma; \Psi}$). -/
theorem memPsiWeightedContinuousOn_psiHilferLinearCauchySol
    {Ψ : ℝ → ℝ} {α β η ω a b : ℝ} {y_a : E} {g : ℝ → E}
    (hΨ : IsPsiScale Ψ a b) (hα₀ : 0 < α) (hω : ω < 1)
    (hg : MemPsiWeightedContinuousOn Ψ ω a b g) :
    MemPsiWeightedContinuousOn Ψ (max (1 - hilferParam α β) ω) a b
      (psiHilferLinearCauchySol Ψ α β η a y_a g) := by
  have hhom : MemPsiWeightedContinuousOn Ψ (1 - hilferParam α β) a b
      (fun t ↦ ((Ψ t - Ψ a) ^ (hilferParam α β - 1) *
        Real.mittagLeffler α (hilferParam α β) (η * (Ψ t - Ψ a) ^ α)) • y_a) := by
    refine memPsiWeightedContinuousOn_iff.mpr
      ⟨fun t ↦ Real.mittagLeffler α (hilferParam α β) (η * (Ψ t - Ψ a) ^ α) • y_a, ?_,
        fun t ht ↦ ?_⟩
    · have hML : Continuous (Real.mittagLeffler α (hilferParam α β)) :=
        (Real.contDiff_mittagLeffler hα₀ (hilferParam α β)).continuous
      have harg : ContinuousOn (fun t ↦ η * (Ψ t - Ψ a) ^ α) (Icc a b) :=
        continuousOn_const.mul ((hΨ.continuousOn.sub continuousOn_const).rpow_const
          fun _ _ ↦ Or.inr hα₀.le)
      exact (hML.comp_continuousOn harg).smul continuousOn_const
    · have ht_pos : 0 < Ψ t - Ψ a :=
        sub_pos.mpr (hΨ.strictMonoOn ⟨le_rfl, hΨ.lt.le⟩ (Ioc_subset_Icc_self ht) ht.1)
      rw [smul_smul, ← mul_assoc, ← Real.rpow_add ht_pos,
        show (1 - hilferParam α β) + (hilferParam α β - 1) = 0 by ring, Real.rpow_zero, one_mul]
  have hint := memPsiWeightedContinuousOn_psiMittagLefflerIntegral (μ := α) (η := η) hΨ hα₀ hα₀
    hω hg
  exact (hhom.mono_weight hΨ (le_max_left _ _)).add (hint.mono_weight hΨ (le_max_right _ _))

/-- Exact $\Psi$-Riemann–Liouville fractional integral of the homogeneous Mittag–Leffler kernel:
for $\alpha, \delta, \mu > 0$ and $t \in (a, b]$,
$$
  I_{a^+}^{\mu; \Psi}\!\bigl(s \mapsto (\Psi(s) - \Psi(a))^{\delta - 1}
    E_{\alpha, \delta}(\eta (\Psi(s) - \Psi(a))^\alpha) \bullet y_a\bigr)(t)
  = (\Psi(t) - \Psi(a))^{\delta + \mu - 1}
    E_{\alpha, \delta + \mu}(\eta (\Psi(t) - \Psi(a))^\alpha) \bullet y_a.
$$ -/
theorem psiRiemannLiouvilleIntegral_sub_rpow_mul_mittagLeffler
    {Ψ : ℝ → ℝ} {α δ μ η a b t : ℝ} (y_a : E)
    (hΨ : IsPsiScale Ψ a b) (hα₀ : 0 < α) (hδ₀ : 0 < δ) (hμ₀ : 0 < μ) (ht : t ∈ Ioc a b) :
    psiRiemannLiouvilleIntegral Ψ μ a
      (fun s ↦ ((Ψ s - Ψ a) ^ (δ - 1) * Real.mittagLeffler α δ (η * (Ψ s - Ψ a) ^ α)) • y_a) t =
      ((Ψ t - Ψ a) ^ (δ + μ - 1) *
        Real.mittagLeffler α (δ + μ) (η * (Ψ t - Ψ a) ^ α)) • y_a := by
  have ht_pos : 0 < Ψ t - Ψ a :=
    sub_pos.mpr (hΨ.strictMonoOn ⟨le_rfl, hΨ.lt.le⟩ (Ioc_subset_Icc_self ht) ht.1)
  let F : ℕ → ℝ → E := fun k s ↦
    ((deriv Ψ s * (Ψ t - Ψ s) ^ (μ - 1) / Real.Gamma μ) *
      (η ^ k / Real.Gamma (α * (k : ℝ) + δ) * (Ψ s - Ψ a) ^ (α * (k : ℝ) + δ - 1))) • y_a
  have hF_int : ∀ k : ℕ, Integrable (F k) (volume.restrict (Ioo a t)) := fun k ↦ by
    have hk_nn : 0 ≤ (1 - δ) + (α * (k : ℝ) + δ) - 1 := by
      have : 0 ≤ α * (k : ℝ) := by positivity
      linarith
    have hmem : MemPsiWeightedContinuousOn Ψ (1 - δ) a b
        (fun s ↦ ((η ^ k / Real.Gamma (α * (k : ℝ) + δ)) *
          (Ψ s - Ψ a) ^ (α * (k : ℝ) + δ - 1)) • y_a) := by
      have h1 := memPsiWeightedContinuousOn_sub_rpow_smul (γ := 1 - δ) (δ := α * (k : ℝ) + δ)
        hΨ hk_nn ((η ^ k / Real.Gamma (α * (k : ℝ) + δ)) • y_a)
      exact h1.congr fun s _ ↦ by dsimp only; rw [smul_smul, mul_comm]
    have hrl := psiRiemannLiouvilleIntegrable_of_memPsiWeightedContinuousOn hΨ hμ₀ (by linarith)
      hmem (Ioc_subset_Icc_self ht)
    rw [psiRiemannLiouvilleIntegrable_iff] at hrl
    exact hrl.congr_fun (fun s _ ↦ by dsimp only [F]; rw [smul_smul]) measurableSet_Ioo
  have hF_eval : ∀ k : ℕ, ∫ s in Ioo a t, F k s =
      (η ^ k / Real.Gamma (α * (k : ℝ) + (δ + μ)) *
        (Ψ t - Ψ a) ^ (α * (k : ℝ) + (δ + μ) - 1)) • y_a := by
    intro k
    have hk : 0 < α * (k : ℝ) + δ := by positivity
    have hpull : ∫ s in Ioo a t, F k s =
        (η ^ k / Real.Gamma (α * (k : ℝ) + δ) *
          psiRiemannLiouvilleIntegral Ψ μ a (fun s ↦ (Ψ s - Ψ a) ^ (α * (k : ℝ) + δ - 1)) t) •
          y_a := by
      rw [integral_smul_const, psiRiemannLiouvilleIntegral_def, ← integral_const_mul]
      congr 1
      refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
      rw [smul_eq_mul]; ring
    rw [hpull, psiRiemannLiouvilleIntegral_sub_rpow hΨ hμ₀ hk ht]
    congr 1
    have hG : Real.Gamma (α * (k : ℝ) + δ) ≠ 0 := (Real.Gamma_pos_of_pos hk).ne'
    rw [show μ + (α * (k : ℝ) + δ) = α * (k : ℝ) + (δ + μ) by ring]
    field_simp [hG]
  have hF_sum : Summable fun k : ℕ ↦ ∫ s in Ioo a t, ‖F k s‖ := by
    have hbase := (summable_real_pow_div_gamma hα₀ (by linarith : 0 < δ + μ)
      (mul_nonneg (abs_nonneg η) (Real.rpow_nonneg ht_pos.le α))).mul_left
      ((Ψ t - Ψ a) ^ (δ + μ - 1) * ‖y_a‖)
    refine Summable.of_nonneg_of_le (fun k ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      hbase
    have hk : 0 < α * (k : ℝ) + δ := by positivity
    have hnorm : ∫ s in Ioo a t, ‖F k s‖ =
        (|η| ^ k / Real.Gamma (α * (k : ℝ) + δ) *
          psiRiemannLiouvilleIntegral Ψ μ a (fun s ↦ (Ψ s - Ψ a) ^ (α * (k : ℝ) + δ - 1)) t) *
          ‖y_a‖ := by
      rw [psiRiemannLiouvilleIntegral_def, ← integral_const_mul, ← integral_mul_const]
      refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
      have hs_cc : s ∈ Icc a b := ⟨hs.1.le, hs.2.le.trans ht.2⟩
      have hs_pos : 0 < Ψ s - Ψ a :=
        sub_pos.mpr (hΨ.strictMonoOn ⟨le_rfl, hΨ.lt.le⟩ hs_cc hs.1)
      have hts_pos : 0 < Ψ t - Ψ s :=
        sub_pos.mpr (hΨ.strictMonoOn hs_cc (Ioc_subset_Icc_self ht) hs.2)
      dsimp only [F]
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, abs_div, abs_div, abs_pow,
        abs_of_pos (mul_pos (hΨ.deriv_pos s hs_cc) (Real.rpow_pos_of_pos hts_pos _)),
        abs_of_pos (Real.Gamma_pos_of_pos hμ₀), abs_of_pos (Real.Gamma_pos_of_pos hk),
        abs_of_pos (Real.rpow_pos_of_pos hs_pos _), smul_eq_mul]
      ring
    rw [hnorm, psiRiemannLiouvilleIntegral_sub_rpow hΨ hμ₀ hk ht]
    have hG : Real.Gamma (α * (k : ℝ) + δ) ≠ 0 := (Real.Gamma_pos_of_pos hk).ne'
    have hpow : (Ψ t - Ψ a) ^ (μ + (α * (k : ℝ) + δ) - 1) =
        (Ψ t - Ψ a) ^ (δ + μ - 1) * ((Ψ t - Ψ a) ^ α) ^ k := by
      rw [← Real.rpow_natCast ((Ψ t - Ψ a) ^ α) k, ← Real.rpow_mul ht_pos.le,
        ← Real.rpow_add ht_pos, show δ + μ - 1 + α * (k : ℝ) = μ + (α * (k : ℝ) + δ) - 1 by ring]
    rw [hpow, mul_pow, show μ + (α * (k : ℝ) + δ) = α * (k : ℝ) + (δ + μ) by ring]
    have heq : |η| ^ k / Real.Gamma (α * (k : ℝ) + δ) *
        (Real.Gamma (α * (k : ℝ) + δ) / Real.Gamma (α * (k : ℝ) + (δ + μ)) *
          ((Ψ t - Ψ a) ^ (δ + μ - 1) * ((Ψ t - Ψ a) ^ α) ^ k)) * ‖y_a‖ =
        (Ψ t - Ψ a) ^ (δ + μ - 1) * ‖y_a‖ *
          (|η| ^ k * ((Ψ t - Ψ a) ^ α) ^ k / Real.Gamma (α * (k : ℝ) + (δ + μ))) := by
      field_simp [hG]
    exact heq.le
  have hts := integral_tsum_of_summable_integral_norm hF_int hF_sum
  have hrhs : (∑' k : ℕ, ∫ s in Ioo a t, F k s) =
      ((Ψ t - Ψ a) ^ (δ + μ - 1) * Real.mittagLeffler α (δ + μ) (η * (Ψ t - Ψ a) ^ α)) • y_a := by
    have hML := Real.hasSum_mittagLeffler hα₀ (δ + μ) (η * (Ψ t - Ψ a) ^ α)
    have h1 := ((hML.mul_left ((Ψ t - Ψ a) ^ (δ + μ - 1))).smul_const y_a).tsum_eq
    rw [← h1]
    congr 1; ext k
    rw [hF_eval k, mul_pow, ← Real.rpow_natCast ((Ψ t - Ψ a) ^ α) k, ← Real.rpow_mul ht_pos.le]
    congr 1
    have hpow : (Ψ t - Ψ a) ^ (δ + μ - 1) * (Ψ t - Ψ a) ^ (α * (k : ℝ)) =
        (Ψ t - Ψ a) ^ (α * (k : ℝ) + (δ + μ) - 1) := by
      rw [← Real.rpow_add ht_pos, show δ + μ - 1 + α * (k : ℝ) = α * (k : ℝ) + (δ + μ) - 1 by ring]
    rw [← hpow]; ring
  rw [← hrhs, hts, psiRiemannLiouvilleIntegral_def]
  refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
  have hs_pos : 0 < Ψ s - Ψ a :=
    sub_pos.mpr (hΨ.strictMonoOn ⟨le_rfl, hΨ.lt.le⟩ ⟨hs.1.le, hs.2.le.trans ht.2⟩ hs.1)
  have hML := Real.hasSum_mittagLeffler hα₀ δ (η * (Ψ s - Ψ a) ^ α)
  have h1 := ((hML.mul_left ((deriv Ψ s * (Ψ t - Ψ s) ^ (μ - 1) / Real.Gamma μ) *
      (Ψ s - Ψ a) ^ (δ - 1))).smul_const y_a).tsum_eq
  rw [smul_smul, ← mul_assoc, ← h1]
  congr 1; ext k
  dsimp only [F]
  rw [mul_pow, ← Real.rpow_natCast ((Ψ s - Ψ a) ^ α) k, ← Real.rpow_mul hs_pos.le]
  congr 1
  have hpow : (Ψ s - Ψ a) ^ (δ - 1) * (Ψ s - Ψ a) ^ (α * (k : ℝ)) =
      (Ψ s - Ψ a) ^ (α * (k : ℝ) + δ - 1) := by
    rw [← Real.rpow_add hs_pos, show δ - 1 + α * (k : ℝ) = α * (k : ℝ) + δ - 1 by ring]
  rw [← hpow]; ring

/-- **Master fractional-integral evaluation of `psiHilferLinearCauchySol`**: for any $\mu > 0$,
$0 < \alpha < 1$, $0 \le \beta \le 1$, $\omega < 1$, $g \in C_{\omega; \Psi}([a, b]; E)$, and
$t \in (a, b]$,
$$
  (I_{a^+}^{\mu; \Psi} y)(t)
  = (\Psi(t) - \Psi(a))^{\gamma + \mu - 1} E_{\alpha, \gamma + \mu}(\eta (\Psi(t) - \Psi(a))^\alpha)
      \bullet y_a
  + \int_{(a, t)} \Psi'(s) (\Psi(t) - \Psi(s))^{\alpha + \mu - 1}
      E_{\alpha, \alpha + \mu}(\eta (\Psi(t) - \Psi(s))^\alpha) \bullet g(s)\,\mathrm{d}s.
$$ -/
theorem psiRiemannLiouvilleIntegral_psiHilferLinearCauchySol
    {Ψ : ℝ → ℝ} {α β μ η ω a b t : ℝ} {y_a : E} {g : ℝ → E}
    (hΨ : IsPsiScale Ψ a b) (hα₀ : 0 < α) (hα₁ : α < 1) (hβ₀ : 0 ≤ β) (hμ₀ : 0 < μ) (hω : ω < 1)
    (hg : MemPsiWeightedContinuousOn Ψ ω a b g) (ht : t ∈ Ioc a b) :
    psiRiemannLiouvilleIntegral Ψ μ a (psiHilferLinearCauchySol Ψ α β η a y_a g) t =
      ((Ψ t - Ψ a) ^ (hilferParam α β + μ - 1) *
          Real.mittagLeffler α (hilferParam α β + μ) (η * (Ψ t - Ψ a) ^ α)) • y_a +
        ∫ s in Ioo a t,
          (deriv Ψ s * (Ψ t - Ψ s) ^ (α + μ - 1) *
            Real.mittagLeffler α (α + μ) (η * (Ψ t - Ψ s) ^ α)) • g s := by
  have hγ_pos : 0 < hilferParam α β := hilferParam_pos hα₀ hα₁.le hβ₀
  have hhom_mem : MemPsiWeightedContinuousOn Ψ (1 - hilferParam α β) a b
      (fun s ↦ ((Ψ s - Ψ a) ^ (hilferParam α β - 1) *
        Real.mittagLeffler α (hilferParam α β) (η * (Ψ s - Ψ a) ^ α)) • y_a) := by
    refine memPsiWeightedContinuousOn_iff.mpr
      ⟨fun s ↦ Real.mittagLeffler α (hilferParam α β) (η * (Ψ s - Ψ a) ^ α) • y_a,
        ((Real.contDiff_mittagLeffler hα₀ _).continuous.comp_continuousOn
          (continuousOn_const.mul ((hΨ.continuousOn.sub continuousOn_const).rpow_const
            fun _ _ ↦ Or.inr hα₀.le))).smul continuousOn_const, fun s hs ↦ ?_⟩
    have hs_pos : 0 < Ψ s - Ψ a :=
      sub_pos.mpr (hΨ.strictMonoOn ⟨le_rfl, hΨ.lt.le⟩ (Ioc_subset_Icc_self hs) hs.1)
    rw [smul_smul, ← mul_assoc, ← Real.rpow_add hs_pos,
      show (1 - hilferParam α β) + (hilferParam α β - 1) = 0 by ring, Real.rpow_zero, one_mul]
  have hint_mem := memPsiWeightedContinuousOn_psiMittagLefflerIntegral (μ := α) (η := η)
    hΨ hα₀ hα₀ hω hg
  have hadd : psiRiemannLiouvilleIntegral Ψ μ a (psiHilferLinearCauchySol Ψ α β η a y_a g) t =
      psiRiemannLiouvilleIntegral Ψ μ a
        (fun s ↦ ((Ψ s - Ψ a) ^ (hilferParam α β - 1) *
          Real.mittagLeffler α (hilferParam α β) (η * (Ψ s - Ψ a) ^ α)) • y_a) t +
      psiRiemannLiouvilleIntegral Ψ μ a
        (fun s ↦ ∫ r in Ioo a s,
          (deriv Ψ r * (Ψ s - Ψ r) ^ (α - 1) *
            Real.mittagLeffler α α (η * (Ψ s - Ψ r) ^ α)) • g r) t :=
    psiRiemannLiouvilleIntegral_add
      (psiRiemannLiouvilleIntegrable_of_memPsiWeightedContinuousOn hΨ hμ₀ (by linarith) hhom_mem
        (Ioc_subset_Icc_self ht))
      (psiRiemannLiouvilleIntegrable_of_memPsiWeightedContinuousOn hΨ hμ₀ hω hint_mem
        (Ioc_subset_Icc_self ht))
  rw [hadd, psiRiemannLiouvilleIntegral_sub_rpow_mul_mittagLeffler y_a hΨ hα₀ hγ_pos hμ₀ ht]
  congr 1
  rw [psiMittagLefflerIntegral_eq_tsum hΨ hα₀ (by linarith : 0 < α + μ) hω hg ht]
  let F : ℕ → ℝ → E := fun k s ↦
    ((deriv Ψ s * (Ψ t - Ψ s) ^ (μ - 1) / Real.Gamma μ) •
      (η ^ k • psiRiemannLiouvilleIntegral Ψ (α + (k : ℝ) * α) a g s))
  have hF_int : ∀ k : ℕ, Integrable (F k) (volume.restrict (Ioo a t)) := fun k ↦ by
    have hk : 0 < α + (k : ℝ) * α := by positivity
    have hmem := (memPsiWeightedContinuousOn_psiRiemannLiouvilleIntegral hΨ hk hω hg).smul (η ^ k)
    exact psiRiemannLiouvilleIntegrable_iff.mp
      (psiRiemannLiouvilleIntegrable_of_memPsiWeightedContinuousOn hΨ hμ₀ hω hmem
        (Ioc_subset_Icc_self ht))
  have hF_eval : ∀ k : ℕ, ∫ s in Ioo a t, F k s =
      η ^ k • psiRiemannLiouvilleIntegral Ψ (α + μ + (k : ℝ) * α) a g t := by
    intro k
    have hk : 0 < α + (k : ℝ) * α := by positivity
    have hdef : ∫ s in Ioo a t, F k s =
        psiRiemannLiouvilleIntegral Ψ μ a
          (fun s ↦ η ^ k • psiRiemannLiouvilleIntegral Ψ (α + (k : ℝ) * α) a g s) t :=
      (psiRiemannLiouvilleIntegral_def Ψ μ a _ t).symm
    rw [hdef, psiRiemannLiouvilleIntegral_const_smul,
      psiRiemannLiouvilleIntegral_comp_of_memPsiWeightedContinuousOn hΨ hμ₀ hk hω hg
        (Ioc_subset_Icc_self ht),
      show μ + (α + (k : ℝ) * α) = α + μ + (k : ℝ) * α by ring]
  have hF_sum : Summable fun k : ℕ ↦ ∫ s in Ioo a t, ‖F k s‖ := by
    have ht_pos : 0 < Ψ t - Ψ a :=
      sub_pos.mpr (hΨ.strictMonoOn ⟨le_rfl, hΨ.lt.le⟩ (Ioc_subset_Icc_self ht) ht.1)
    have hnorm_g := memPsiWeightedContinuousOn_norm hΨ hg
    have hbase := (summable_real_pow_div_gamma hα₀ (by linarith : 0 < 1 - ω + (α + μ))
      (mul_nonneg (abs_nonneg η) (Real.rpow_nonneg ht_pos.le α))).mul_left
      (Real.Gamma (1 - ω) * (Ψ t - Ψ a) ^ (α + μ - ω) * psiWeightedContinuousNorm Ψ ω a b g)
    refine Summable.of_nonneg_of_le (fun k ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      hbase
    have hk : 0 < α + (k : ℝ) * α := by positivity
    have hnorm_le : ∫ s in Ioo a t, ‖F k s‖ ≤
        |η| ^ k * psiRiemannLiouvilleIntegral Ψ μ a
          (psiRiemannLiouvilleIntegral Ψ (α + (k : ℝ) * α) a (fun r ↦ ‖g r‖)) t := by
      have hint_rhs : IntegrableOn
          (fun s ↦ |η| ^ k * ((deriv Ψ s * (Ψ t - Ψ s) ^ (μ - 1) / Real.Gamma μ) *
            psiRiemannLiouvilleIntegral Ψ (α + (k : ℝ) * α) a (fun r ↦ ‖g r‖) s)) (Ioo a t) := by
        have hmem_I := memPsiWeightedContinuousOn_psiRiemannLiouvilleIntegral hΨ hk hω hnorm_g
        exact (psiRiemannLiouvilleIntegrable_iff.mp
          (psiRiemannLiouvilleIntegrable_of_memPsiWeightedContinuousOn hΨ hμ₀ hω hmem_I
            (Ioc_subset_Icc_self ht))).const_mul (|η| ^ k)
      rw [psiRiemannLiouvilleIntegral_def, ← integral_const_mul]
      refine setIntegral_mono_on (hF_int k).norm hint_rhs measurableSet_Ioo fun s hs ↦ ?_
      have hs_cc : s ∈ Icc a b := ⟨hs.1.le, hs.2.le.trans ht.2⟩
      have hker : 0 ≤ deriv Ψ s * (Ψ t - Ψ s) ^ (μ - 1) / Real.Gamma μ :=
        div_nonneg (mul_nonneg (hΨ.deriv_pos s hs_cc).le
          (Real.rpow_nonneg
            (sub_pos.mpr (hΨ.strictMonoOn hs_cc (Ioc_subset_Icc_self ht) hs.2)).le _))
          (Real.Gamma_pos_of_pos hμ₀).le
      dsimp only [F]
      rw [norm_smul, norm_smul, Real.norm_of_nonneg hker, Real.norm_eq_abs, abs_pow, smul_eq_mul]
      have hnb := norm_psiRiemannLiouvilleIntegral_le hΨ hk hs_cc
        (psiRiemannLiouvilleIntegrable_of_memPsiWeightedContinuousOn hΨ hk hω hg hs_cc)
      calc (deriv Ψ s * (Ψ t - Ψ s) ^ (μ - 1) / Real.Gamma μ) *
            (|η| ^ k * ‖psiRiemannLiouvilleIntegral Ψ (α + (k : ℝ) * α) a g s‖)
          = |η| ^ k * ((deriv Ψ s * (Ψ t - Ψ s) ^ (μ - 1) / Real.Gamma μ) *
              ‖psiRiemannLiouvilleIntegral Ψ (α + (k : ℝ) * α) a g s‖) := by ring
        _ ≤ |η| ^ k * ((deriv Ψ s * (Ψ t - Ψ s) ^ (μ - 1) / Real.Gamma μ) *
              psiRiemannLiouvilleIntegral Ψ (α + (k : ℝ) * α) a (fun r ↦ ‖g r‖) s) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hnb hker)
              (pow_nonneg (abs_nonneg η) k)
    rw [psiRiemannLiouvilleIntegral_comp_of_memPsiWeightedContinuousOn hΨ hμ₀ hk hω hnorm_g
      (Ioc_subset_Icc_self ht)] at hnorm_le
    have hbd := psiRiemannLiouvilleIntegral_norm_le_bound hΨ
      (by positivity : 0 < μ + (α + (k : ℝ) * α)) hω hg ht
    have hpow : (Ψ t - Ψ a) ^ (μ + (α + (k : ℝ) * α) - ω) =
        (Ψ t - Ψ a) ^ (α + μ - ω) * ((Ψ t - Ψ a) ^ α) ^ k := by
      rw [← Real.rpow_natCast ((Ψ t - Ψ a) ^ α) k, ← Real.rpow_mul ht_pos.le,
        ← Real.rpow_add ht_pos, show α + μ - ω + α * (k : ℝ) = μ + (α + (k : ℝ) * α) - ω by ring]
    refine hnorm_le.trans ?_
    calc |η| ^ k * psiRiemannLiouvilleIntegral Ψ (μ + (α + (k : ℝ) * α)) a (fun r ↦ ‖g r‖) t
        ≤ |η| ^ k * (Real.Gamma (1 - ω) / Real.Gamma (1 - ω + (μ + (α + (k : ℝ) * α))) *
            (Ψ t - Ψ a) ^ (μ + (α + (k : ℝ) * α) - ω) * psiWeightedContinuousNorm Ψ ω a b g) :=
          mul_le_mul_of_nonneg_left hbd (pow_nonneg (abs_nonneg η) k)
      _ = Real.Gamma (1 - ω) * (Ψ t - Ψ a) ^ (α + μ - ω) * psiWeightedContinuousNorm Ψ ω a b g *
            ((|η| * (Ψ t - Ψ a) ^ α) ^ k / Real.Gamma (α * (k : ℝ) + (1 - ω + (α + μ)))) := by
          rw [hpow, mul_pow,
            show 1 - ω + (μ + (α + (k : ℝ) * α)) = α * (k : ℝ) + (1 - ω + (α + μ)) by ring]
          ring
  have hts := integral_tsum_of_summable_integral_norm hF_int hF_sum
  have hlhs : (∑' k : ℕ, ∫ s in Ioo a t, F k s) =
      ∑' k : ℕ, η ^ k • psiRiemannLiouvilleIntegral Ψ (α + μ + (k : ℝ) * α) a g t := by
    congr 1; ext k; exact hF_eval k
  rw [← hlhs, hts, psiRiemannLiouvilleIntegral_def]
  refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
  have hs_oc : s ∈ Ioc a b := ⟨hs.1, hs.2.le.trans ht.2⟩
  rw [psiMittagLefflerIntegral_eq_tsum hΨ hα₀ hα₀ hω hg hs_oc]
  have hsum_s := summable_psiMittagLeffler_term (η := η) hΨ hα₀ hα₀ hω hg hs_oc
  dsimp only [F]
  exact ((hsum_s.hasSum.const_smul (deriv Ψ s * (Ψ t - Ψ s) ^ (μ - 1) / Real.Gamma μ)).tsum_eq).symm

/-- **Volterra solution verification for `psiHilferLinearCauchySol`**: for $0 < \alpha < 1$,
$0 \le \beta \le 1$, $\eta \in \mathbb{R}$, $\omega < 1$, and $g \in C_{\omega; \Psi}([a, b]; E)$,
`psiHilferLinearCauchySol Ψ α β η a y_a g` solves the linear $\Psi$-Hilfer Volterra integral
equation $y(t) = \frac{(\Psi(t) - \Psi(a))^{\gamma - 1}}{\Gamma(\gamma)} \bullet y_a +
I_{a^+}^{\alpha; \Psi}(\eta \bullet y + g)(t)$ on $(a, b]$. -/
theorem isPsiHilferVolterraSolution_psiHilferLinearCauchySol
    {Ψ : ℝ → ℝ} {α β η ω a b : ℝ} {y_a : E} {g : ℝ → E}
    (hΨ : IsPsiScale Ψ a b) (hα₀ : 0 < α) (hα₁ : α < 1) (hβ₀ : 0 ≤ β) (hω : ω < 1)
    (hg : MemPsiWeightedContinuousOn Ψ ω a b g) :
    IsPsiHilferVolterraSolution Ψ α β a b (fun p ↦ η • p.2 + g p.1) y_a
      (psiHilferLinearCauchySol Ψ α β η a y_a g) := by
  rw [isPsiHilferVolterraSolution_iff]
  intro t ht
  set γ := hilferParam α β
  set y := psiHilferLinearCauchySol Ψ α β η a y_a g
  have hγ_pos : 0 < γ := hilferParam_pos hα₀ hα₁.le hβ₀
  have hμ_lt : max (1 - γ) ω < 1 := max_lt (by linarith) hω
  have hy_mem := memPsiWeightedContinuousOn_psiHilferLinearCauchySol (β := β) (η := η) (y_a := y_a)
    hΨ hα₀ hω hg
  rw [psiRiemannLiouvilleIntegral_add
      (psiRiemannLiouvilleIntegrable_of_memPsiWeightedContinuousOn hΨ hα₀ hμ_lt (hy_mem.smul η)
        (Ioc_subset_Icc_self ht))
      (psiRiemannLiouvilleIntegrable_of_memPsiWeightedContinuousOn hΨ hα₀ hω hg
        (Ioc_subset_Icc_self ht)),
    psiRiemannLiouvilleIntegral_const_smul,
    psiRiemannLiouvilleIntegral_psiHilferLinearCauchySol hΨ hα₀ hα₁ hβ₀ hα₀ hω hg ht]
  have ht_pos : 0 < Ψ t - Ψ a :=
    sub_pos.mpr (hΨ.strictMonoOn ⟨le_rfl, hΨ.lt.le⟩ (Ioc_subset_Icc_self ht) ht.1)
  have hhom_id :
      ((Ψ t - Ψ a) ^ (γ - 1) / Real.Gamma γ) • y_a +
        η • (((Ψ t - Ψ a) ^ (γ + α - 1) *
          Real.mittagLeffler α (γ + α) (η * (Ψ t - Ψ a) ^ α)) • y_a) =
        ((Ψ t - Ψ a) ^ (γ - 1) * Real.mittagLeffler α γ (η * (Ψ t - Ψ a) ^ α)) • y_a := by
    rw [smul_smul, ← add_smul]
    congr 1
    have hshift := Real.mul_mittagLeffler_add_left hα₀ γ (η * (Ψ t - Ψ a) ^ α)
    rw [add_comm α γ] at hshift
    have hpow : (Ψ t - Ψ a) ^ (γ + α - 1) = (Ψ t - Ψ a) ^ (γ - 1) * (Ψ t - Ψ a) ^ α := by
      rw [← Real.rpow_add ht_pos, show γ - 1 + α = γ + α - 1 by ring]
    rw [hpow, show η * ((Ψ t - Ψ a) ^ (γ - 1) * (Ψ t - Ψ a) ^ α *
        Real.mittagLeffler α (γ + α) (η * (Ψ t - Ψ a) ^ α)) =
        (Ψ t - Ψ a) ^ (γ - 1) * ((η * (Ψ t - Ψ a) ^ α) *
          Real.mittagLeffler α (γ + α) (η * (Ψ t - Ψ a) ^ α)) by ring, hshift]
    ring
  have hint_id :
      η • (∫ s in Ioo a t,
        (deriv Ψ s * (Ψ t - Ψ s) ^ (α + α - 1) *
          Real.mittagLeffler α (α + α) (η * (Ψ t - Ψ s) ^ α)) • g s) +
        psiRiemannLiouvilleIntegral Ψ α a g t =
      ∫ s in Ioo a t,
        (deriv Ψ s * (Ψ t - Ψ s) ^ (α - 1) *
          Real.mittagLeffler α α (η * (Ψ t - Ψ s) ^ α)) • g s := by
    have hint1 : IntegrableOn
        (fun s ↦ η • ((deriv Ψ s * (Ψ t - Ψ s) ^ (α + α - 1) *
          Real.mittagLeffler α (α + α) (η * (Ψ t - Ψ s) ^ α)) • g s)) (Ioo a t) := by
      have hbd_cont : ContinuousOn
          (fun s ↦ Real.mittagLeffler α (α + α) (η * (Ψ t - Ψ s) ^ α)) (Icc a t) :=
        (Real.contDiff_mittagLeffler hα₀ _).continuous.comp_continuousOn
          (continuousOn_const.mul
            ((continuousOn_const.sub (hΨ.continuousOn.mono (Icc_subset_Icc_right ht.2))).rpow_const
              fun _ _ ↦ Or.inr hα₀.le))
      obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hbd_cont
      have hrl := psiRiemannLiouvilleIntegrable_of_memPsiWeightedContinuousOn hΨ
        (by linarith : 0 < α + α) hω hg (Ioc_subset_Icc_self ht)
      rw [psiRiemannLiouvilleIntegrable_iff] at hrl
      refine ((hrl.norm.const_mul (|η| * (Real.Gamma (α + α) * C)))).mono' ?_ ?_
      · have hcont_g := (hg.continuousOn_Ioc hΨ).mono
          (fun s hs ↦ ⟨hs.1, hs.2.le.trans ht.2⟩ : Ioo a t ⊆ Ioc a b)
        have hsub_oo : Ioo a t ⊆ Icc a b := fun s hs ↦ ⟨hs.1.le, hs.2.le.trans ht.2⟩
        have hcont_k : ContinuousOn (fun s ↦ deriv Ψ s * (Ψ t - Ψ s) ^ (α + α - 1)) (Ioo a t) :=
          (hΨ.continuousOn_deriv.mono hsub_oo).mul
            ((continuousOn_const.sub (hΨ.continuousOn.mono hsub_oo)).rpow_const
              fun s hs ↦ Or.inl (sub_pos.mpr
                (hΨ.strictMonoOn (hsub_oo hs) (Ioc_subset_Icc_self ht) hs.2)).ne')
        exact ((continuousOn_const.smul ((hcont_k.mul (hbd_cont.mono Ioo_subset_Icc_self)).smul
          hcont_g))).aestronglyMeasurable measurableSet_Ioo
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        have hs_cc : s ∈ Icc a b := ⟨hs.1.le, hs.2.le.trans ht.2⟩
        have hts_pos : 0 < Ψ t - Ψ s :=
          sub_pos.mpr (hΨ.strictMonoOn hs_cc (Ioc_subset_Icc_self ht) hs.2)
        have hG : 0 < Real.Gamma (α + α) := Real.Gamma_pos_of_pos (by linarith)
        have hML_bd := hC s (Ioo_subset_Icc_self hs)
        have hk_nn : 0 ≤ deriv Ψ s * (Ψ t - Ψ s) ^ (α + α - 1) :=
          mul_nonneg (hΨ.deriv_pos s hs_cc).le (Real.rpow_nonneg hts_pos.le _)
        rw [norm_smul, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          Real.norm_of_nonneg (div_nonneg hk_nn hG.le),
          abs_mul, abs_of_pos (mul_pos (hΨ.deriv_pos s hs_cc) (Real.rpow_pos_of_pos hts_pos _))]
        have h1 : |Real.mittagLeffler α (α + α) (η * (Ψ t - Ψ s) ^ α)| ≤ C := by
          simpa [Real.norm_eq_abs] using hML_bd
        calc |η| * (deriv Ψ s * (Ψ t - Ψ s) ^ (α + α - 1) *
              |Real.mittagLeffler α (α + α) (η * (Ψ t - Ψ s) ^ α)| * ‖g s‖)
            ≤ |η| * (deriv Ψ s * (Ψ t - Ψ s) ^ (α + α - 1) * C * ‖g s‖) := by
              gcongr
          _ = |η| * (Real.Gamma (α + α) * C) *
                (deriv Ψ s * (Ψ t - Ψ s) ^ (α + α - 1) / Real.Gamma (α + α) * ‖g s‖) := by
              field_simp [hG.ne']
    have hint2 := psiRiemannLiouvilleIntegrable_of_memPsiWeightedContinuousOn hΨ hα₀ hω hg
      (Ioc_subset_Icc_self ht)
    rw [psiRiemannLiouvilleIntegrable_iff] at hint2
    rw [← integral_smul, psiRiemannLiouvilleIntegral_def, ← integral_add hint1 hint2]
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    have hts_pos : 0 < Ψ t - Ψ s :=
      sub_pos.mpr (hΨ.strictMonoOn ⟨hs.1.le, hs.2.le.trans ht.2⟩ (Ioc_subset_Icc_self ht) hs.2)
    have hshift := Real.mul_mittagLeffler_add_left hα₀ α (η * (Ψ t - Ψ s) ^ α)
    have hpow : (Ψ t - Ψ s) ^ (α + α - 1) = (Ψ t - Ψ s) ^ (α - 1) * (Ψ t - Ψ s) ^ α := by
      rw [← Real.rpow_add hts_pos, show α - 1 + α = α + α - 1 by ring]
    rw [smul_smul, ← add_smul]
    congr 1
    calc η * (deriv Ψ s * (Ψ t - Ψ s) ^ (α + α - 1) *
            Real.mittagLeffler α (α + α) (η * (Ψ t - Ψ s) ^ α)) +
          deriv Ψ s * (Ψ t - Ψ s) ^ (α - 1) / Real.Gamma α
        = deriv Ψ s * (Ψ t - Ψ s) ^ (α - 1) *
            ((η * (Ψ t - Ψ s) ^ α) * Real.mittagLeffler α (α + α) (η * (Ψ t - Ψ s) ^ α) +
              (Real.Gamma α)⁻¹) := by rw [hpow]; ring
      _ = deriv Ψ s * (Ψ t - Ψ s) ^ (α - 1) *
            Real.mittagLeffler α α (η * (Ψ t - Ψ s) ^ α) := by rw [hshift]; ring
  dsimp only [y]
  rw [psiHilferLinearCauchySol_def, smul_add, ← add_assoc,
    add_assoc (((Ψ t - Ψ a) ^ (γ - 1) / Real.Gamma γ) • y_a),
    ← add_assoc (((Ψ t - Ψ a) ^ (γ - 1) / Real.Gamma γ) • y_a)]
  calc ((Ψ t - Ψ a) ^ (γ - 1) * Real.mittagLeffler α γ (η * (Ψ t - Ψ a) ^ α)) • y_a +
        ∫ s in Ioo a t,
          (deriv Ψ s * (Ψ t - Ψ s) ^ (α - 1) *
            Real.mittagLeffler α α (η * (Ψ t - Ψ s) ^ α)) • g s
      = (((Ψ t - Ψ a) ^ (γ - 1) / Real.Gamma γ) • y_a +
          η • (((Ψ t - Ψ a) ^ (γ + α - 1) *
            Real.mittagLeffler α (γ + α) (η * (Ψ t - Ψ a) ^ α)) • y_a)) +
        (η • (∫ s in Ioo a t,
          (deriv Ψ s * (Ψ t - Ψ s) ^ (α + α - 1) *
            Real.mittagLeffler α (α + α) (η * (Ψ t - Ψ s) ^ α)) • g s) +
          psiRiemannLiouvilleIntegral Ψ α a g t) := by
        rw [hhom_id, hint_id]
    _ = _ := by abel

/-- **Exact evaluation of $\widetilde{I}_{a^+}^{1 - \gamma; \Psi} y(t)$ for
`psiHilferLinearCauchySol`**: for $0 < \alpha < 1$, $0 \le \beta \le 1$, $\omega < 1$,
$g \in C_{\omega; \Psi}([a, b]; E)$, and $t \in (a, b]$,
$$
  (\widetilde{I}_{a^+}^{1 - \gamma; \Psi} y)(t)
  = E_{\alpha, 1}(\eta (\Psi(t) - \Psi(a))^\alpha) \bullet y_a
  + \int_{(a, t)} \Psi'(s) (\Psi(t) - \Psi(s))^{\alpha - \gamma}
      E_{\alpha, \alpha + 1 - \gamma}(\eta (\Psi(t) - \Psi(s))^\alpha) \bullet g(s)\,\mathrm{d}s.
$$ -/
theorem unitalPsiRiemannLiouvilleIntegral_psiHilferLinearCauchySol
    {Ψ : ℝ → ℝ} {α β η ω a b t : ℝ} {y_a : E} {g : ℝ → E}
    (hΨ : IsPsiScale Ψ a b) (hα₀ : 0 < α) (hα₁ : α < 1) (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1)
    (hω : ω < 1) (hg : MemPsiWeightedContinuousOn Ψ ω a b g) (ht : t ∈ Ioc a b) :
    unitalPsiRiemannLiouvilleIntegral Ψ (1 - hilferParam α β) a
      (psiHilferLinearCauchySol Ψ α β η a y_a g) t =
      Real.mittagLeffler α 1 (η * (Ψ t - Ψ a) ^ α) • y_a +
        ∫ s in Ioo a t,
          (deriv Ψ s * (Ψ t - Ψ s) ^ (α - hilferParam α β) *
            Real.mittagLeffler α (α + 1 - hilferParam α β) (η * (Ψ t - Ψ s) ^ α)) • g s := by
  rcases hβ₁.eq_or_lt with rfl | hβ_lt
  · simp [hilferParam_one_right, unitalPsiRiemannLiouvilleIntegral_zero_order,
      psiHilferLinearCauchySol_def]
  · have h1γ_pos : 0 < 1 - hilferParam α β := sub_pos.mpr (hilferParam_lt_one hα₁ hβ_lt)
    rw [unitalPsiRiemannLiouvilleIntegral_of_pos h1γ_pos,
      psiRiemannLiouvilleIntegral_psiHilferLinearCauchySol hΨ hα₀ hα₁ hβ₀ h1γ_pos hω hg ht]
    have h1 : hilferParam α β + (1 - hilferParam α β) = 1 := by ring
    have h3 : α + (1 - hilferParam α β) = α + 1 - hilferParam α β := by ring
    have h2 : α + 1 - hilferParam α β - 1 = α - hilferParam α β := by ring
    simp only [h1, sub_self, Real.rpow_zero, one_mul, h3, h2]

/-- **Uniqueness for linear constant-coefficient $\Psi$-Hilfer Volterra equations** on
$C_{\omega; \Psi}([a, b]; E)$ ($\omega < 1$): proved via the generalized $\Psi$-fractional
Gronwall inequality. -/
theorem eqOn_psiHilferLinearCauchySol_of_isPsiHilferVolterraSolution
    {Ψ : ℝ → ℝ} {α β η ω a b : ℝ} {y_a : E} {g y : ℝ → E}
    (hΨ : IsPsiScale Ψ a b) (hα₀ : 0 < α) (hα₁ : α < 1) (hβ₀ : 0 ≤ β) (hω : ω < 1)
    (hg : MemPsiWeightedContinuousOn Ψ ω a b g)
    (hy : MemPsiWeightedContinuousOn Ψ ω a b y)
    (hvolt : IsPsiHilferVolterraSolution Ψ α β a b (fun p ↦ η • p.2 + g p.1) y_a y) :
    EqOn y (psiHilferLinearCauchySol Ψ α β η a y_a g) (Ioc a b) := by
  set y_sol := psiHilferLinearCauchySol Ψ α β η a y_a g
  set μ := max (1 - hilferParam α β) ω
  have hγ_pos : 0 < hilferParam α β := hilferParam_pos hα₀ hα₁.le hβ₀
  have hμ_lt : μ < 1 := max_lt (by linarith) hω
  have hsol_volt := isPsiHilferVolterraSolution_psiHilferLinearCauchySol (β := β) (η := η)
    (y_a := y_a) hΨ hα₀ hα₁ hβ₀ hω hg
  have hdiff_mem : MemPsiWeightedContinuousOn Ψ μ a b (fun s ↦ y s - y_sol s) :=
    (hy.mono_weight hΨ (le_max_right _ _)).sub
      (memPsiWeightedContinuousOn_psiHilferLinearCauchySol (β := β) (η := η) (y_a := y_a)
        hΨ hα₀ hω hg)
  let u : ℝ → ℝ := fun s ↦ if s = a then 0 else ‖y s - y_sol s‖
  have hu_mem : MemPsiWeightedContinuousOn Ψ μ a b u := by
    obtain ⟨G, hG_cont, hGf⟩ := memPsiWeightedContinuousOn_iff.mp hdiff_mem
    refine memPsiWeightedContinuousOn_iff.mpr ⟨fun s ↦ ‖G s‖, hG_cont.norm, fun s hs ↦ ?_⟩
    have hs_pos : 0 < Ψ s - Ψ a :=
      sub_pos.mpr (hΨ.strictMonoOn ⟨le_rfl, hΨ.lt.le⟩ (Ioc_subset_Icc_self hs) hs.1)
    dsimp only [u]
    simp only [hs.1.ne', ↓reduceIte, hGf s hs, norm_smul,
      Real.norm_of_nonneg (Real.rpow_nonneg hs_pos.le _), smul_eq_mul]
  have hu_int : IntervalIntegrable u volume a b := by
    have hcomp := (memPsiWeightedContinuousOn_iff_comp_invFun hΨ).mp hu_mem
    have h1 := hcomp.intervalIntegrable hμ_lt ⟨hΨ.map_lt.le, le_rfl⟩
    obtain ⟨m, _, hm_pos, hbounds⟩ := hΨ.exists_deriv_bounds
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hΨ.lt.le]
    have h1_oo := (intervalIntegrable_iff_integrableOn_Ioo_of_le hΨ.map_lt.le).mp h1
    rw [← hΨ.image_Ioo ⟨hΨ.lt.le, le_rfl⟩,
      integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
        (fun τ hτ ↦ (hΨ.hasDerivWithinAt τ (Ioo_subset_Icc_self hτ)).mono Ioo_subset_Icc_self)
        (hΨ.injOn.mono Ioo_subset_Icc_self)] at h1_oo
    refine (h1_oo.norm.const_mul m⁻¹).mono'
      (((hu_mem.continuousOn_Ioc hΨ).mono Ioo_subset_Ioc_self).aestronglyMeasurable
        measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
    have hτ_cc := Ioo_subset_Icc_self hτ
    have hpos := hΨ.deriv_pos τ hτ_cc
    rw [smul_eq_mul, abs_of_pos hpos, Function.comp_apply, hΨ.invFun_apply hτ_cc,
      norm_mul, Real.norm_of_nonneg hpos.le, Real.norm_eq_abs, ← mul_assoc]
    calc |u τ| = 1 * |u τ| := (one_mul _).symm
      _ ≤ (m⁻¹ * deriv Ψ τ) * |u τ| :=
        mul_le_mul_of_nonneg_right
          (by rw [inv_mul_eq_div, one_le_div hm_pos]; exact (hbounds τ hτ_cc).1)
          (abs_nonneg _)
  have hstep : ∀ r ∈ Ioc a b,
      u r ≤ 0 + (|η| / Real.Gamma α) * ∫ τ in a..r, deriv Ψ τ * (Ψ r - Ψ τ) ^ (α - 1) * u τ := by
    intro r hr
    have hr_cc := Ioc_subset_Icc_self hr
    dsimp only [u]; simp only [hr.1.ne', ↓reduceIte, zero_add]
    have hsub : y r - y_sol r =
        η • psiRiemannLiouvilleIntegral Ψ α a (fun s ↦ y s - y_sol s) r := by
      rw [isPsiHilferVolterraSolution_iff.mp hvolt r hr]
      dsimp only [y_sol]
      rw [isPsiHilferVolterraSolution_iff.mp hsol_volt r hr, add_sub_add_left_eq_sub,
        ← psiRiemannLiouvilleIntegral_sub
        (psiRiemannLiouvilleIntegrable_of_memPsiWeightedContinuousOn hΨ hα₀ hμ_lt
          (((hy.mono_weight hΨ (le_max_right _ _)).smul η).add
            (hg.mono_weight hΨ (le_max_right _ _))) hr_cc)
        (psiRiemannLiouvilleIntegrable_of_memPsiWeightedContinuousOn hΨ hα₀ hμ_lt
          (((memPsiWeightedContinuousOn_psiHilferLinearCauchySol (β := β) (η := η) (y_a := y_a)
            hΨ hα₀ hω hg).smul η).add (hg.mono_weight hΨ (le_max_right _ _))) hr_cc),
        ← psiRiemannLiouvilleIntegral_const_smul]
      refine psiRiemannLiouvilleIntegral_congr fun s _ ↦ ?_
      rw [add_sub_add_right_eq_sub, smul_sub]
    rw [hsub, norm_smul, Real.norm_eq_abs]
    have hnb := norm_psiRiemannLiouvilleIntegral_le hΨ hα₀ hr_cc
      (psiRiemannLiouvilleIntegrable_of_memPsiWeightedContinuousOn hΨ hα₀ hμ_lt hdiff_mem hr_cc)
    refine (mul_le_mul_of_nonneg_left hnb (abs_nonneg η)).trans_eq ?_
    rw [psiRiemannLiouvilleIntegral_eq_inv_gamma_smul_intervalIntegral _ hr.1.le, smul_eq_mul,
      div_eq_mul_inv, mul_assoc]
    congr 1; congr 1
    rw [intervalIntegral.integral_of_le hr.1.le, intervalIntegral.integral_of_le hr.1.le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦ ?_
    simp only [hτ.1.ne', ↓reduceIte, smul_eq_mul]
  intro t ht
  have hgron := psi_fractional_gronwall_of_memPsiWeightedContinuousOn (v := fun _ ↦ (0 : ℝ))
    (g := fun _ ↦ |η| / Real.Gamma α) hΨ hα₀ hμ_lt
    (MemPsiWeightedContinuousOn.zero_fun Ψ μ a b) (fun _ _ ↦ le_rfl)
    (fun s hs ↦ by dsimp only [u]; simp only [hs.1.ne', ↓reduceIte]; exact norm_nonneg _)
    hu_int (fun _ _ ↦ div_nonneg (abs_nonneg η) (Real.Gamma_pos_of_pos hα₀).le)
    (fun _ _ _ _ _ ↦ le_rfl) (by simp [u]) hstep (Ioc_subset_Icc_self ht)
  simp only [mul_zero, intervalIntegral.integral_zero, add_zero, u, ht.1.ne', ↓reduceIte] at hgron
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hgron)

/-- **Uniqueness for classical `IsPsiHilferCauchySolution`**: every classically $\Psi$-Hilfer
differentiable solution of ${}^H D_{a^+}^{\alpha, \beta; \Psi} y - \eta \bullet y = g$ with
initial limit $y_a$ agrees on $(a, b]$ with `psiHilferLinearCauchySol Ψ α β η a y_a g`. -/
theorem eqOn_psiHilferLinearCauchySol_of_isPsiHilferCauchySolution
    {Ψ : ℝ → ℝ} {α β η ω a b : ℝ} {y_a : E} {g y : ℝ → E}
    (hΨ : IsPsiScale Ψ a b) (hα₀ : 0 < α) (hα₁ : α < 1) (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1)
    (hω : ω < 1)
    (hg : MemPsiWeightedContinuousOn Ψ (1 - hilferParam α β) a b g)
    (hy : MemPsiWeightedContinuousOn Ψ (1 - hilferParam α β) a b y)
    (hdiff : ∀ s ∈ Ioo a b,
      DifferentiableAt ℝ (unitalPsiRiemannLiouvilleIntegral Ψ (1 - hilferParam α β) a y) s)
    (hd_mem : ∃ d, MemPsiWeightedContinuousOn Ψ ω a b d ∧
      EqOn (fun s ↦ (deriv Ψ s)⁻¹ •
        deriv (unitalPsiRiemannLiouvilleIntegral Ψ (1 - hilferParam α β) a y) s) d (Ioo a b))
    (hcauchy : IsPsiHilferCauchySolution Ψ α β a b (fun p ↦ η • p.2 + g p.1) y_a y) :
    EqOn y (psiHilferLinearCauchySol Ψ α β η a y_a g) (Ioc a b) := by
  have h1γ_lt : 1 - hilferParam α β < 1 := by linarith [hilferParam_pos hα₀ hα₁.le hβ₀]
  have hvolt := isPsiHilferVolterraSolution_of_cauchy_of_deriv_memPsiWeightedContinuousOn
    hΨ hα₀ hα₁ hβ₀ hβ₁ hω hy ((hy.smul η).add hg) hdiff hd_mem hcauchy
  exact eqOn_psiHilferLinearCauchySol_of_isPsiHilferVolterraSolution hΨ hα₀ hα₁ hβ₀ h1γ_lt hg hy
    hvolt

omit [CompleteSpace E] in
/-- Base-case witness: when $\eta = 0$, `psiHilferLinearCauchySol` collapses to the exact
$\Psi$-Volterra initial-plus-integral formula. -/
theorem psiHilferLinearCauchySol_zero_coeff
    {Ψ : ℝ → ℝ} {α β a : ℝ} {y_a : E} {g : ℝ → E} {t : ℝ} :
    psiHilferLinearCauchySol Ψ α β 0 a y_a g t =
      ((Ψ t - Ψ a) ^ (hilferParam α β - 1) / Real.Gamma (hilferParam α β)) • y_a +
        psiRiemannLiouvilleIntegral Ψ α a g t := by
  rw [psiHilferLinearCauchySol_def, psiRiemannLiouvilleIntegral_def]
  simp only [zero_mul, Real.mittagLeffler_zero, div_eq_mul_inv]

omit [CompleteSpace E] in
/-- Homogeneous witness: when $g = 0$, `psiHilferLinearCauchySol` equals the pure Mittag–Leffler
fundamental solution. -/
theorem psiHilferLinearCauchySol_zero_forcing
    {Ψ : ℝ → ℝ} {α β η a : ℝ} {y_a : E} {t : ℝ} :
    psiHilferLinearCauchySol Ψ α β η a y_a 0 t =
      ((Ψ t - Ψ a) ^ (hilferParam α β - 1) *
        Real.mittagLeffler α (hilferParam α β) (η * (Ψ t - Ψ a) ^ α)) • y_a := by
  simp [psiHilferLinearCauchySol_def]

end LinearCauchy

end PaperLib.MeasureTheory
