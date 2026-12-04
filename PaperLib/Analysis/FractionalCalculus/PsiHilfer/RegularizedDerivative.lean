module

public import PaperLib.Analysis.FractionalCalculus.PsiHilfer.HilferDerivative

/-!
# Regularized $\Psi$-Hilfer Fractional Derivatives on Weighted Continuous Spaces

Develops the right-limit initial-value functional
$\mathcal{I}_{a^+}^{1 - \gamma; \Psi} y(a^+)$ and the Riemann–Liouville-regularized $\Psi$-Hilfer
fractional derivative on weighted continuous spaces $C_{1 - \gamma; \Psi}([a, b]; E)$ over general
real normed and Banach spaces $E$, for any strictly increasing $C^1$ profile $\Psi$ satisfying
`PaperLib.MeasureTheory.IsPsiScale`.

For $0 < \alpha < 1$, $0 \le \beta \le 1$, and $\gamma = \alpha + \beta(1 - \alpha)$, the
regularized $\Psi$-Hilfer derivative
$$
  D_{a^+; \mathrm{reg}}^{\alpha, \beta; \Psi} y(t)
  := (\Psi'(t))^{-1} \bullet \frac{\mathrm{d}}{\mathrm{d}t}
     I_{a^+}^{1 - \alpha; \Psi}\!\left(s \mapsto y(s) -
       \frac{(\Psi(s) - \Psi(a))^{\gamma - 1}}{\Gamma(\gamma)} \bullet
       \mathcal{I}_{a^+}^{1 - \gamma; \Psi} y(a^+)\right)\!(t)
$$
coincides with the classical Sousa–Oliveira $\Psi$-Hilfer derivative
`PaperLib.MeasureTheory.psiHilferDeriv` on every classically $\Psi$-Hilfer differentiable function
(and unconditionally when $\beta = 0$), while yielding an exact equivalence with
`PaperLib.MeasureTheory.IsPsiHilferVolterraSolution` across all forcing functions in
$C_{1 - \gamma; \Psi}([a, b]; E)$ without extra smoothness hypotheses.

## Main declarations

- `PaperLib.MeasureTheory.psiRLInitVal`: right-hand initial-value functional
  $\lim_{s \to a^+} (\widetilde{I}_{a^+}^{1 - \gamma; \Psi} y)(s)$, together with automatic
  existence on $C_{1 - \gamma; \Psi}([a, b]; E)$, linearity, monotonicity, and power rules.
- `PaperLib.MeasureTheory.regPsiHilferDeriv`, `PaperLib.MeasureTheory.IsRegPsiHilferDiff`:
  the regularized $\Psi$-Hilfer derivative and its interior differentiability domain.
- `PaperLib.MeasureTheory.psiRiemannLiouvilleIntegral_regPsiHilferDeriv_eq_sub`,
  `PaperLib.MeasureTheory.isPsiHilferVolterraSolution_iff_regPsiHilferDeriv`,
  `PaperLib.MeasureTheory.regPsiHilferDeriv_eq_psiHilferDeriv`,
  `PaperLib.MeasureTheory.regPsiHilferDeriv_zero_type`,
  `PaperLib.MeasureTheory.isRegPsiHilferDiff_sub_rpow_and_eq`:
  left-inversion, exact Volterra equivalence, agreement with
  `PaperLib.MeasureTheory.psiHilferDeriv`, type-$0$ reduction, and power rule.
-/

public section

open Filter _root_.MeasureTheory Set
open scoped Topology Interval

namespace PaperLib.MeasureTheory

/-! ### 1. Right-Limit Initial Value Functional on $C_{1 - \gamma; \Psi}([a, b]; E)$ -/

section PsiRLInitVal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Right-hand initial-value functional
$\lim_{s \to a^+} (\widetilde{I}_{a^+}^{1 - \gamma; \Psi} y)(s)$
associated with a $\Psi$-Hilfer operator of order $\alpha$ and type $\beta$
($\gamma = \alpha + \beta(1 - \alpha)$). -/
noncomputable def psiRLInitVal (Ψ : ℝ → ℝ) (α β a : ℝ) (y : ℝ → E) : E :=
  limUnder (𝓝[>] a) (unitalPsiRiemannLiouvilleIntegral Ψ (1 - hilferParam α β) a y)

/-- Definitional unfolding of `PaperLib.MeasureTheory.psiRLInitVal`. -/
lemma psiRLInitVal_def (Ψ : ℝ → ℝ) (α β a : ℝ) (y : ℝ → E) :
    psiRLInitVal Ψ α β a y =
      limUnder (𝓝[>] a) (unitalPsiRiemannLiouvilleIntegral Ψ (1 - hilferParam α β) a y) := by
  rfl

/-- If $\widetilde{I}_{a^+}^{1 - \gamma; \Psi} y(s) \to y_a$ as $s \to a^+$, then
`psiRLInitVal Ψ α β a y = y_a`. -/
theorem psiRLInitVal_eq_of_tendsto {Ψ : ℝ → ℝ} {α β a : ℝ} {y : ℝ → E} {y_a : E}
    (ht : Tendsto (unitalPsiRiemannLiouvilleIntegral Ψ (1 - hilferParam α β) a y)
      (𝓝[>] a) (𝓝 y_a)) :
    psiRLInitVal Ψ α β a y = y_a :=
  ht.limUnder_eq

/-- For every $y \in C_{1 - \gamma; \Psi}([a, b]; E)$ with $0 < \alpha < 1$ and $0 \le \beta \le 1$,
$\widetilde{I}_{a^+}^{1 - \gamma; \Psi} y(s)$ has a finite limit as $s \to a^+$, which equals
`psiRLInitVal Ψ α β a y`. -/
theorem tendsto_unitalPsiRiemannLiouvilleIntegral_psiRLInitVal
    {Ψ : ℝ → ℝ} {α β a b : ℝ} {y : ℝ → E}
    (hΨ : IsPsiScale Ψ a b) (hα₀ : 0 < α) (hα₁ : α < 1) (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1)
    (hy : MemPsiWeightedContinuousOn Ψ (1 - hilferParam α β) a b y) :
    Tendsto (unitalPsiRiemannLiouvilleIntegral Ψ (1 - hilferParam α β) a y)
      (𝓝[>] a) (𝓝 (psiRLInitVal Ψ α β a y)) := by
  have hmem0 : MemPsiWeightedContinuousOn Ψ 0 a b
      (unitalPsiRiemannLiouvilleIntegral Ψ (1 - hilferParam α β) a y) := by
    rcases hβ₁.eq_or_lt with rfl | hβ_lt
    · simp only [hilferParam_one_right, sub_self, unitalPsiRiemannLiouvilleIntegral_zero_order_fun]
      simpa [hilferParam_one_right] using hy
    · have h1γ_pos : 0 < 1 - hilferParam α β :=
        sub_pos.mpr (hilferParam_lt_one hα₁ hβ_lt)
      have h1γ_lt : 1 - hilferParam α β < 1 := by
        linarith [hilferParam_pos hα₀ hα₁.le hβ₀]
      have h0 := memPsiWeightedContinuousOn_zero_psiRiemannLiouvilleIntegral hΨ h1γ_pos h1γ_lt
        le_rfl hy
      exact h0.congr fun t _ ↦ (unitalPsiRiemannLiouvilleIntegral_of_pos h1γ_pos a y t).symm
  obtain ⟨g, hg_cont, hfg⟩ := memPsiWeightedContinuousOn_iff.mp hmem0
  have htend : Tendsto (unitalPsiRiemannLiouvilleIntegral Ψ (1 - hilferParam α β) a y)
      (𝓝[>] a) (𝓝 (g a)) := by
    have hg_tend : Tendsto g (𝓝[>] a) (𝓝 (g a)) :=
      (hg_cont a ⟨le_rfl, hΨ.lt.le⟩).mono_left
        (nhdsWithin_le_iff.mpr (mem_of_superset (Ioc_mem_nhdsGT hΨ.lt) Ioc_subset_Icc_self))
    refine hg_tend.congr' ?_
    filter_upwards [Ioc_mem_nhdsGT hΨ.lt] with t ht
    simpa only [Real.rpow_zero, one_smul] using hfg t ht
  rwa [psiRLInitVal_eq_of_tendsto htend]

/-- `psiRLInitVal` depends only on the values of $y$ on $(a, b]$. -/
theorem psiRLInitVal_congr {Ψ : ℝ → ℝ} {α β a b : ℝ} {y₁ y₂ : ℝ → E}
    (hab : a < b) (heq : EqOn y₁ y₂ (Ioc a b)) :
    psiRLInitVal Ψ α β a y₁ = psiRLInitVal Ψ α β a y₂ := by
  rw [psiRLInitVal_def, psiRLInitVal_def]
  have hev : unitalPsiRiemannLiouvilleIntegral Ψ (1 - hilferParam α β) a y₁ =ᶠ[𝓝[>] a]
      unitalPsiRiemannLiouvilleIntegral Ψ (1 - hilferParam α β) a y₂ := by
    filter_upwards [Ioc_mem_nhdsGT hab] with t ht
    by_cases h0 : 1 - hilferParam α β = 0
    · rw [h0, unitalPsiRiemannLiouvilleIntegral_zero_order,
        unitalPsiRiemannLiouvilleIntegral_zero_order, heq ht]
    · rw [unitalPsiRiemannLiouvilleIntegral_of_ne_zero h0,
        unitalPsiRiemannLiouvilleIntegral_of_ne_zero h0]
      exact psiRiemannLiouvilleIntegral_congr fun s hs ↦ heq ⟨hs.1, hs.2.le.trans ht.2⟩
  unfold limUnder
  rw [Filter.map_congr hev]

/-- `psiRLInitVal` of the zero function is $0$. -/
@[simp, grind =]
theorem psiRLInitVal_zero (Ψ : ℝ → ℝ) (α β a : ℝ) :
    psiRLInitVal Ψ α β a (fun _ ↦ (0 : E)) = 0 := by
  apply psiRLInitVal_eq_of_tendsto
  have hfun : unitalPsiRiemannLiouvilleIntegral Ψ (1 - hilferParam α β) a (fun _ ↦ (0 : E)) =
      fun _ ↦ (0 : E) := by
    ext t
    by_cases h0 : 1 - hilferParam α β = 0
    · rw [h0, unitalPsiRiemannLiouvilleIntegral_zero_order]
    · rw [unitalPsiRiemannLiouvilleIntegral_of_ne_zero h0]
      exact psiRiemannLiouvilleIntegral_zero Ψ (1 - hilferParam α β) a t
  rw [hfun]
  exact tendsto_const_nhds

/-- Additivity of `psiRLInitVal` on $C_{1 - \gamma; \Psi}([a, b]; E)$. -/
theorem psiRLInitVal_add {Ψ : ℝ → ℝ} {α β a b : ℝ} {y₁ y₂ : ℝ → E}
    (hΨ : IsPsiScale Ψ a b) (hα₀ : 0 < α) (hα₁ : α < 1) (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1)
    (hy₁ : MemPsiWeightedContinuousOn Ψ (1 - hilferParam α β) a b y₁)
    (hy₂ : MemPsiWeightedContinuousOn Ψ (1 - hilferParam α β) a b y₂) :
    psiRLInitVal Ψ α β a (fun t ↦ y₁ t + y₂ t) =
      psiRLInitVal Ψ α β a y₁ + psiRLInitVal Ψ α β a y₂ := by
  have h1 := tendsto_unitalPsiRiemannLiouvilleIntegral_psiRLInitVal hΨ hα₀ hα₁ hβ₀ hβ₁ hy₁
  have h2 := tendsto_unitalPsiRiemannLiouvilleIntegral_psiRLInitVal hΨ hα₀ hα₁ hβ₀ hβ₁ hy₂
  apply psiRLInitVal_eq_of_tendsto
  refine (h1.add h2).congr' ?_
  filter_upwards [Ioc_mem_nhdsGT hΨ.lt] with t ht
  by_cases h0 : 1 - hilferParam α β = 0
  · simp [h0, unitalPsiRiemannLiouvilleIntegral_zero_order]
  · have h1γ_pos : 0 < 1 - hilferParam α β :=
      lt_of_le_of_ne (sub_nonneg.mpr (hilferParam_le_one hα₁.le hβ₁)) (Ne.symm h0)
    have h1γ_lt : 1 - hilferParam α β < 1 := by
      linarith [hilferParam_pos hα₀ hα₁.le hβ₀]
    rw [unitalPsiRiemannLiouvilleIntegral_of_pos h1γ_pos,
      unitalPsiRiemannLiouvilleIntegral_of_pos h1γ_pos,
      unitalPsiRiemannLiouvilleIntegral_of_pos h1γ_pos]
    exact (psiRiemannLiouvilleIntegral_add
      (psiRiemannLiouvilleIntegrable_of_memPsiWeightedContinuousOn hΨ h1γ_pos h1γ_lt hy₁
        (Ioc_subset_Icc_self ht))
      (psiRiemannLiouvilleIntegrable_of_memPsiWeightedContinuousOn hΨ h1γ_pos h1γ_lt hy₂
        (Ioc_subset_Icc_self ht))).symm

/-- Scalar homogeneity of `psiRLInitVal` on $C_{1 - \gamma; \Psi}([a, b]; E)$. -/
theorem psiRLInitVal_const_smul {Ψ : ℝ → ℝ} {α β a b : ℝ} {y : ℝ → E}
    (hΨ : IsPsiScale Ψ a b) (hα₀ : 0 < α) (hα₁ : α < 1) (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1)
    (hy : MemPsiWeightedContinuousOn Ψ (1 - hilferParam α β) a b y) (c : ℝ) :
    psiRLInitVal Ψ α β a (fun t ↦ c • y t) = c • psiRLInitVal Ψ α β a y := by
  have h1 := tendsto_unitalPsiRiemannLiouvilleIntegral_psiRLInitVal hΨ hα₀ hα₁ hβ₀ hβ₁ hy
  apply psiRLInitVal_eq_of_tendsto
  refine (h1.const_smul c).congr' ?_
  filter_upwards [Ioc_mem_nhdsGT hΨ.lt] with t _
  by_cases h0 : 1 - hilferParam α β = 0
  · simp [h0, unitalPsiRiemannLiouvilleIntegral_zero_order]
  · rw [unitalPsiRiemannLiouvilleIntegral_of_ne_zero h0,
      unitalPsiRiemannLiouvilleIntegral_of_ne_zero h0,
      psiRiemannLiouvilleIntegral_const_smul]

/-- Subtractivity of `psiRLInitVal` on $C_{1 - \gamma; \Psi}([a, b]; E)$. -/
theorem psiRLInitVal_sub {Ψ : ℝ → ℝ} {α β a b : ℝ} {y₁ y₂ : ℝ → E}
    (hΨ : IsPsiScale Ψ a b) (hα₀ : 0 < α) (hα₁ : α < 1) (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1)
    (hy₁ : MemPsiWeightedContinuousOn Ψ (1 - hilferParam α β) a b y₁)
    (hy₂ : MemPsiWeightedContinuousOn Ψ (1 - hilferParam α β) a b y₂) :
    psiRLInitVal Ψ α β a (fun t ↦ y₁ t - y₂ t) =
      psiRLInitVal Ψ α β a y₁ - psiRLInitVal Ψ α β a y₂ := by
  have hsub : (fun t ↦ y₁ t - y₂ t) = fun t ↦ y₁ t + (-1 : ℝ) • y₂ t := by
    ext t; simp [sub_eq_add_neg]
  rw [hsub, psiRLInitVal_add hΨ hα₀ hα₁ hβ₀ hβ₁ hy₁ (hy₂.smul (-1)),
    psiRLInitVal_const_smul hΨ hα₀ hα₁ hβ₀ hβ₁ hy₂ (-1)]
  simp [sub_eq_add_neg]

/-- Monotonicity of `psiRLInitVal` for real-valued functions in $C_{1 - \gamma; \Psi}([a, b])$. -/
theorem psiRLInitVal_mono {Ψ : ℝ → ℝ} {α β a b : ℝ} {y₁ y₂ : ℝ → ℝ}
    (hΨ : IsPsiScale Ψ a b) (hα₀ : 0 < α) (hα₁ : α < 1) (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1)
    (hy₁ : MemPsiWeightedContinuousOn Ψ (1 - hilferParam α β) a b y₁)
    (hy₂ : MemPsiWeightedContinuousOn Ψ (1 - hilferParam α β) a b y₂)
    (hle : ∀ t ∈ Ioc a b, y₁ t ≤ y₂ t) :
    psiRLInitVal Ψ α β a y₁ ≤ psiRLInitVal Ψ α β a y₂ := by
  have h1 := tendsto_unitalPsiRiemannLiouvilleIntegral_psiRLInitVal hΨ hα₀ hα₁ hβ₀ hβ₁ hy₁
  have h2 := tendsto_unitalPsiRiemannLiouvilleIntegral_psiRLInitVal hΨ hα₀ hα₁ hβ₀ hβ₁ hy₂
  refine le_of_tendsto_of_tendsto h1 h2 ?_
  filter_upwards [Ioc_mem_nhdsGT hΨ.lt] with t ht
  by_cases h0 : 1 - hilferParam α β = 0
  · simpa [h0, unitalPsiRiemannLiouvilleIntegral_zero_order] using hle t ht
  · have h1γ_pos : 0 < 1 - hilferParam α β :=
      lt_of_le_of_ne (sub_nonneg.mpr (hilferParam_le_one hα₁.le hβ₁)) (Ne.symm h0)
    have h1γ_lt : 1 - hilferParam α β < 1 := by
      linarith [hilferParam_pos hα₀ hα₁.le hβ₀]
    rw [unitalPsiRiemannLiouvilleIntegral_of_pos h1γ_pos,
      unitalPsiRiemannLiouvilleIntegral_of_pos h1γ_pos]
    exact psiRiemannLiouvilleIntegral_mono_on hΨ h1γ_pos (Ioc_subset_Icc_self ht)
      (psiRiemannLiouvilleIntegrable_of_memPsiWeightedContinuousOn hΨ h1γ_pos h1γ_lt hy₁
        (Ioc_subset_Icc_self ht))
      (psiRiemannLiouvilleIntegrable_of_memPsiWeightedContinuousOn hΨ h1γ_pos h1γ_lt hy₂
        (Ioc_subset_Icc_self ht))
      (fun s hs ↦ hle s ⟨hs.1, hs.2.le.trans ht.2⟩)

/-- Power rule for `unitalPsiRiemannLiouvilleIntegral` of order $1 - \gamma$ on $(a, b]$. -/
theorem unitalPsiRiemannLiouvilleIntegral_one_sub_hilferParam_sub_rpow
    {Ψ : ℝ → ℝ} {α β δ a b t : ℝ}
    (hΨ : IsPsiScale Ψ a b) (hα₁ : α < 1) (hβ₁ : β ≤ 1) (hδ : 0 < δ) (ht : t ∈ Ioc a b) :
    unitalPsiRiemannLiouvilleIntegral Ψ (1 - hilferParam α β) a
      (fun s ↦ (Ψ s - Ψ a) ^ (δ - 1)) t =
      Real.Gamma δ / Real.Gamma (1 - hilferParam α β + δ) *
        (Ψ t - Ψ a) ^ (1 - hilferParam α β + δ - 1) := by
  rcases hβ₁.eq_or_lt with rfl | hβ_lt
  · simp only [hilferParam_one_right, sub_self, unitalPsiRiemannLiouvilleIntegral_zero_order,
      zero_add]
    have hG : Real.Gamma δ ≠ 0 := (Real.Gamma_pos_of_pos hδ).ne'
    rw [div_self hG, one_mul]
  · have h1γ_pos : 0 < 1 - hilferParam α β :=
      sub_pos.mpr (hilferParam_lt_one hα₁ hβ_lt)
    rw [unitalPsiRiemannLiouvilleIntegral_of_pos h1γ_pos]
    exact psiRiemannLiouvilleIntegral_sub_rpow hΨ h1γ_pos hδ ht

/-- For $\delta > \gamma$, `psiRLInitVal` vanishes on $(\Psi(t) - \Psi(a))^{\delta - 1}$. -/
theorem psiRLInitVal_sub_rpow_eq_zero {Ψ : ℝ → ℝ} {α β δ a b : ℝ}
    (hΨ : IsPsiScale Ψ a b) (hα₀ : 0 < α) (hα₁ : α < 1) (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1)
    (hδ : hilferParam α β < δ) :
    psiRLInitVal Ψ α β a (fun s ↦ (Ψ s - Ψ a) ^ (δ - 1)) = 0 := by
  have hγ_pos : 0 < hilferParam α β := hilferParam_pos hα₀ hα₁.le hβ₀
  have hδ_pos : 0 < δ := hγ_pos.trans hδ
  have hexp : 0 < 1 - hilferParam α β + δ - 1 := by linarith
  apply psiRLInitVal_eq_of_tendsto
  have hΨ_tend : Tendsto (fun t ↦ Ψ t - Ψ a) (𝓝[>] a) (𝓝 0) := by
    have h1 : Tendsto Ψ (𝓝[>] a) (𝓝 (Ψ a)) :=
      (hΨ.continuousOn a ⟨le_rfl, hΨ.lt.le⟩).mono_left
        (nhdsWithin_le_iff.mpr (mem_of_superset (Ioc_mem_nhdsGT hΨ.lt) Ioc_subset_Icc_self))
    have h2 : Tendsto (fun t ↦ Ψ t - Ψ a) (𝓝[>] a) (𝓝 (Ψ a - Ψ a)) :=
      h1.sub (tendsto_const_nhds (x := Ψ a))
    rwa [sub_self] at h2
  have hrpow : Tendsto (fun t ↦ (Ψ t - Ψ a) ^ (1 - hilferParam α β + δ - 1)) (𝓝[>] a) (𝓝 0) := by
    have h0 := (Real.continuous_rpow_const hexp.le).continuousAt.tendsto.comp hΨ_tend
    rw [Real.zero_rpow hexp.ne'] at h0
    exact h0
  have hmul : Tendsto (fun t ↦
      Real.Gamma δ / Real.Gamma (1 - hilferParam α β + δ) *
        (Ψ t - Ψ a) ^ (1 - hilferParam α β + δ - 1)) (𝓝[>] a) (𝓝 0) := by
    have h1 := hrpow.const_mul (Real.Gamma δ / Real.Gamma (1 - hilferParam α β + δ))
    rwa [mul_zero] at h1
  refine hmul.congr' ?_
  filter_upwards [Ioc_mem_nhdsGT hΨ.lt] with t ht
  exact (unitalPsiRiemannLiouvilleIntegral_one_sub_hilferParam_sub_rpow hΨ hα₁ hβ₁ hδ_pos ht).symm

/-- `psiRLInitVal` on the fundamental singular kernel
$t \mapsto ((\Psi(t) - \Psi(a))^{\gamma - 1} / \Gamma(\gamma)) \bullet c$ equals $c$. -/
theorem psiRLInitVal_sub_rpow_div_gamma_smul [CompleteSpace E] {Ψ : ℝ → ℝ} {α β a b : ℝ}
    (hΨ : IsPsiScale Ψ a b) (hα₀ : 0 < α) (hα₁ : α < 1) (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) (c : E) :
    psiRLInitVal Ψ α β a
      (fun s ↦ ((Ψ s - Ψ a) ^ (hilferParam α β - 1) / Real.Gamma (hilferParam α β)) • c) = c := by
  have hγ_pos : 0 < hilferParam α β := hilferParam_pos hα₀ hα₁.le hβ₀
  apply psiRLInitVal_eq_of_tendsto
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Ioc_mem_nhdsGT hΨ.lt] with t ht
  rw [unitalPsiRiemannLiouvilleIntegral_eq_unital_comp_invFun hΨ (Ioc_subset_Icc_self ht)]
  rcases hβ₁.eq_or_lt with rfl | hβ_lt
  · simp [hilferParam_one_right, unitalRiemannLiouvilleIntegral_zero_order]
  · have h1γ_pos : 0 < 1 - hilferParam α β := sub_pos.mpr (hilferParam_lt_one hα₁ hβ_lt)
    rw [unitalRiemannLiouvilleIntegral_of_pos h1γ_pos]
    have hcongr : riemannLiouvilleIntegral (1 - hilferParam α β) (Ψ a)
        ((fun s ↦ ((Ψ s - Ψ a) ^ (hilferParam α β - 1) / Real.Gamma (hilferParam α β)) • c) ∘
          IsPsiScale.invFun Ψ a b) (Ψ t) =
        riemannLiouvilleIntegral (1 - hilferParam α β) (Ψ a)
          (fun u ↦ ((u - Ψ a) ^ (hilferParam α β - 1) / Real.Gamma (hilferParam α β)) • c)
          (Ψ t) := by
      refine riemannLiouvilleIntegral_congr fun u hu ↦ ?_
      have hu_cc : u ∈ Icc (Ψ a) (Ψ b) :=
        ⟨hu.1.le, hu.2.le.trans (hΨ.strictMonoOn.monotoneOn (Ioc_subset_Icc_self ht)
          ⟨hΨ.lt.le, le_rfl⟩ ht.2)⟩
      simp only [Function.comp_apply, hΨ.apply_invFun hu_cc]
    rw [hcongr]
    exact (riemannLiouvilleIntegral_sub_rpow_div_gamma_smul hγ_pos h1γ_pos
      (hΨ.strictMonoOn ⟨le_rfl, hΨ.lt.le⟩ (Ioc_subset_Icc_self ht) ht.1) c).symm

end PsiRLInitVal

/-! ### 2. Regularized $\Psi$-Hilfer Derivative and Volterra Equivalence -/

section RegPsiHilferDeriv

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Regularized (Riemann–Liouville-extended) $\Psi$-Hilfer derivative of order $\alpha$ and type
$\beta$ anchored at $a$:
$$
  D_{a^+; \mathrm{reg}}^{\alpha, \beta; \Psi} y(t)
  := (\Psi'(t))^{-1} \bullet \frac{\mathrm{d}}{\mathrm{d}t}
     I_{a^+}^{1 - \alpha; \Psi}\!\left(s \mapsto y(s) -
       \frac{(\Psi(s) - \Psi(a))^{\gamma - 1}}{\Gamma(\gamma)} \bullet
       \mathrm{psiRLInitVal}\,\Psi\,\alpha\,\beta\,a\,y\right)\!(t).
$$ -/
noncomputable def regPsiHilferDeriv (Ψ : ℝ → ℝ) (α β a : ℝ) (y : ℝ → E) (t : ℝ) : E :=
  (deriv Ψ t)⁻¹ •
    deriv (psiRiemannLiouvilleIntegral Ψ (1 - α) a
      (fun s ↦ y s -
        ((Ψ s - Ψ a) ^ (hilferParam α β - 1) / Real.Gamma (hilferParam α β)) •
          psiRLInitVal Ψ α β a y)) t

/-- Definitional unfolding of `PaperLib.MeasureTheory.regPsiHilferDeriv`. -/
lemma regPsiHilferDeriv_def (Ψ : ℝ → ℝ) (α β a : ℝ) (y : ℝ → E) (t : ℝ) :
    regPsiHilferDeriv Ψ α β a y t =
      (deriv Ψ t)⁻¹ •
        deriv (psiRiemannLiouvilleIntegral Ψ (1 - α) a
          (fun s ↦ y s -
            ((Ψ s - Ψ a) ^ (hilferParam α β - 1) / Real.Gamma (hilferParam α β)) •
              psiRLInitVal Ψ α β a y)) t := by
  rfl

/-- Interior differentiability predicate guaranteeing that `regPsiHilferDeriv Ψ α β a y` is
classically defined on $(a, b)$ without totalized derivative defaults. -/
def IsRegPsiHilferDiff (Ψ : ℝ → ℝ) (α β a b : ℝ) (y : ℝ → E) : Prop :=
  ∀ t ∈ Ioo a b,
    DifferentiableAt ℝ
      (psiRiemannLiouvilleIntegral Ψ (1 - α) a
        (fun s ↦ y s -
          ((Ψ s - Ψ a) ^ (hilferParam α β - 1) / Real.Gamma (hilferParam α β)) •
            psiRLInitVal Ψ α β a y)) t

@[grind =]
theorem isRegPsiHilferDiff_iff {Ψ : ℝ → ℝ} {α β a b : ℝ} {y : ℝ → E} :
    IsRegPsiHilferDiff Ψ α β a b y ↔
      ∀ t ∈ Ioo a b,
        DifferentiableAt ℝ
          (psiRiemannLiouvilleIntegral Ψ (1 - α) a
            (fun s ↦ y s -
              ((Ψ s - Ψ a) ^ (hilferParam α β - 1) / Real.Gamma (hilferParam α β)) •
                psiRLInitVal Ψ α β a y)) t := by
  rfl

/-- `MemPsiWeightedContinuousOn` is monotone in the weight exponent $\omega_1 \le \omega_2$. -/
theorem MemPsiWeightedContinuousOn.mono_weight {Ψ : ℝ → ℝ} {ω₁ ω₂ a b : ℝ} {h : ℝ → E}
    (hΨ : IsPsiScale Ψ a b) (hh : MemPsiWeightedContinuousOn Ψ ω₁ a b h) (hle : ω₁ ≤ ω₂) :
    MemPsiWeightedContinuousOn Ψ ω₂ a b h := by
  rw [memPsiWeightedContinuousOn_iff_comp_invFun hΨ] at hh ⊢
  exact hh.mono_weight hle

/-- Two functions in weighted spaces that agree on $(a, b)$ agree on $(a, b]$. -/
theorem eqOn_Ioc_of_eqOn_Ioo_of_memPsiWeightedContinuousOn {Ψ : ℝ → ℝ} {ω₁ ω₂ a b : ℝ}
    {f g : ℝ → E} (hΨ : IsPsiScale Ψ a b)
    (hf : MemPsiWeightedContinuousOn Ψ ω₁ a b f)
    (hg : MemPsiWeightedContinuousOn Ψ ω₂ a b g)
    (hfg : EqOn f g (Ioo a b)) : EqOn f g (Ioc a b) := by
  have h1 := eqOn_Ioc_of_eqOn_Ioo_of_memWeightedContinuousOn
    ((memPsiWeightedContinuousOn_iff_comp_invFun hΨ).mp hf)
    ((memPsiWeightedContinuousOn_iff_comp_invFun hΨ).mp hg)
    (fun u hu ↦ hfg (hΨ.invFun_mem_Ioo ⟨hΨ.lt.le, le_rfl⟩ hu))
  intro t ht
  have hu : Ψ t ∈ Ioc (Ψ a) (Ψ b) :=
    hΨ.image_Ioc ⟨hΨ.lt.le, le_rfl⟩ ▸ mem_image_of_mem Ψ ht
  simpa only [Function.comp_apply, hΨ.invFun_apply (Ioc_subset_Icc_self ht)] using h1 hu

private lemma memPsiWeightedContinuousOn_sub_init_kernel {Ψ : ℝ → ℝ} {α β a b : ℝ}
    (hΨ : IsPsiScale Ψ a b) (c : E) :
    MemPsiWeightedContinuousOn Ψ (1 - hilferParam α β) a b
      (fun s ↦ ((Ψ s - Ψ a) ^ (hilferParam α β - 1) / Real.Gamma (hilferParam α β)) • c) := by
  have hsm := memPsiWeightedContinuousOn_sub_rpow_smul (γ := 1 - hilferParam α β)
    (δ := hilferParam α β) hΨ (by linarith) ((Real.Gamma (hilferParam α β))⁻¹ • c)
  exact hsm.congr fun s _ ↦ by dsimp only; rw [smul_smul, div_eq_mul_inv]

private lemma psiRL_sub_init_add_eventuallyEq {Ψ : ℝ → ℝ} {α β a b t : ℝ} {y₁ y₂ : ℝ → E}
    (hΨ : IsPsiScale Ψ a b) (hα₀ : 0 < α) (hα₁ : α < 1) (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1)
    (hy₁ : MemPsiWeightedContinuousOn Ψ (1 - hilferParam α β) a b y₁)
    (hy₂ : MemPsiWeightedContinuousOn Ψ (1 - hilferParam α β) a b y₂)
    (ht : t ∈ Ioo a b) :
    psiRiemannLiouvilleIntegral Ψ (1 - α) a
      (fun s ↦ (y₁ s + y₂ s) -
        ((Ψ s - Ψ a) ^ (hilferParam α β - 1) / Real.Gamma (hilferParam α β)) •
          psiRLInitVal Ψ α β a (fun r ↦ y₁ r + y₂ r)) =ᶠ[𝓝 t]
      fun r ↦ psiRiemannLiouvilleIntegral Ψ (1 - α) a
          (fun s ↦ y₁ s - ((Ψ s - Ψ a) ^ (hilferParam α β - 1) / Real.Gamma (hilferParam α β)) •
            psiRLInitVal Ψ α β a y₁) r +
        psiRiemannLiouvilleIntegral Ψ (1 - α) a
          (fun s ↦ y₂ s - ((Ψ s - Ψ a) ^ (hilferParam α β - 1) / Real.Gamma (hilferParam α β)) •
            psiRLInitVal Ψ α β a y₂) r := by
  have h1α_pos : 0 < 1 - α := sub_pos.mpr hα₁
  have h1γ_lt : 1 - hilferParam α β < 1 := by linarith [hilferParam_pos hα₀ hα₁.le hβ₀]
  have hinit := psiRLInitVal_add hΨ hα₀ hα₁ hβ₀ hβ₁ hy₁ hy₂
  have hz₁ := hy₁.sub (memPsiWeightedContinuousOn_sub_init_kernel hΨ (psiRLInitVal Ψ α β a y₁))
  have hz₂ := hy₂.sub (memPsiWeightedContinuousOn_sub_init_kernel hΨ (psiRLInitVal Ψ α β a y₂))
  filter_upwards [isOpen_Ioo.mem_nhds ht] with r hr
  have hr_cc := Ioo_subset_Icc_self hr
  have hfun : (fun s ↦ (y₁ s + y₂ s) -
      ((Ψ s - Ψ a) ^ (hilferParam α β - 1) / Real.Gamma (hilferParam α β)) •
        psiRLInitVal Ψ α β a (fun u ↦ y₁ u + y₂ u)) =
      fun s ↦ (y₁ s - ((Ψ s - Ψ a) ^ (hilferParam α β - 1) / Real.Gamma (hilferParam α β)) •
          psiRLInitVal Ψ α β a y₁) +
        (y₂ s - ((Ψ s - Ψ a) ^ (hilferParam α β - 1) / Real.Gamma (hilferParam α β)) •
          psiRLInitVal Ψ α β a y₂) := by
    ext s; rw [hinit, smul_add]; abel
  rw [hfun]
  exact psiRiemannLiouvilleIntegral_add
    (psiRiemannLiouvilleIntegrable_of_memPsiWeightedContinuousOn hΨ h1α_pos h1γ_lt hz₁ hr_cc)
    (psiRiemannLiouvilleIntegrable_of_memPsiWeightedContinuousOn hΨ h1α_pos h1γ_lt hz₂ hr_cc)

private lemma psiRL_sub_init_const_smul_eq {Ψ : ℝ → ℝ} {α β a b : ℝ} {y : ℝ → E}
    (hΨ : IsPsiScale Ψ a b) (hα₀ : 0 < α) (hα₁ : α < 1) (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1)
    (hy : MemPsiWeightedContinuousOn Ψ (1 - hilferParam α β) a b y) (c : ℝ) :
    psiRiemannLiouvilleIntegral Ψ (1 - α) a
      (fun s ↦ c • y s -
        ((Ψ s - Ψ a) ^ (hilferParam α β - 1) / Real.Gamma (hilferParam α β)) •
          psiRLInitVal Ψ α β a (fun r ↦ c • y r)) =
      c • psiRiemannLiouvilleIntegral Ψ (1 - α) a
        (fun s ↦ y s -
          ((Ψ s - Ψ a) ^ (hilferParam α β - 1) / Real.Gamma (hilferParam α β)) •
            psiRLInitVal Ψ α β a y) := by
  have hinit := psiRLInitVal_const_smul hΨ hα₀ hα₁ hβ₀ hβ₁ hy c
  ext r
  have hfun : (fun s ↦ c • y s -
      ((Ψ s - Ψ a) ^ (hilferParam α β - 1) / Real.Gamma (hilferParam α β)) •
        psiRLInitVal Ψ α β a (fun u ↦ c • y u)) =
      fun s ↦ c • (y s -
        ((Ψ s - Ψ a) ^ (hilferParam α β - 1) / Real.Gamma (hilferParam α β)) •
          psiRLInitVal Ψ α β a y) := by
    ext s; rw [hinit, smul_sub, smul_comm]
  rw [hfun, psiRiemannLiouvilleIntegral_const_smul, Pi.smul_apply]

/-- Additivity of `IsRegPsiHilferDiff` on $C_{1 - \gamma; \Psi}([a, b]; E)$. -/
theorem isRegPsiHilferDiff_add {Ψ : ℝ → ℝ} {α β a b : ℝ} {y₁ y₂ : ℝ → E}
    (hΨ : IsPsiScale Ψ a b) (hα₀ : 0 < α) (hα₁ : α < 1) (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1)
    (hy₁ : MemPsiWeightedContinuousOn Ψ (1 - hilferParam α β) a b y₁)
    (hy₂ : MemPsiWeightedContinuousOn Ψ (1 - hilferParam α β) a b y₂)
    (hd₁ : IsRegPsiHilferDiff Ψ α β a b y₁) (hd₂ : IsRegPsiHilferDiff Ψ α β a b y₂) :
    IsRegPsiHilferDiff Ψ α β a b (fun s ↦ y₁ s + y₂ s) := fun t ht ↦
  ((hd₁ t ht).add (hd₂ t ht)).congr_of_eventuallyEq
    (psiRL_sub_init_add_eventuallyEq hΨ hα₀ hα₁ hβ₀ hβ₁ hy₁ hy₂ ht)

/-- Additivity of `regPsiHilferDeriv` on $(a, b)$. -/
theorem regPsiHilferDeriv_add {Ψ : ℝ → ℝ} {α β a b t : ℝ} {y₁ y₂ : ℝ → E}
    (hΨ : IsPsiScale Ψ a b) (hα₀ : 0 < α) (hα₁ : α < 1) (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1)
    (hy₁ : MemPsiWeightedContinuousOn Ψ (1 - hilferParam α β) a b y₁)
    (hy₂ : MemPsiWeightedContinuousOn Ψ (1 - hilferParam α β) a b y₂)
    (hd₁ : IsRegPsiHilferDiff Ψ α β a b y₁) (hd₂ : IsRegPsiHilferDiff Ψ α β a b y₂)
    (ht : t ∈ Ioo a b) :
    regPsiHilferDeriv Ψ α β a (fun s ↦ y₁ s + y₂ s) t =
      regPsiHilferDeriv Ψ α β a y₁ t + regPsiHilferDeriv Ψ α β a y₂ t := by
  rw [regPsiHilferDeriv_def, regPsiHilferDeriv_def, regPsiHilferDeriv_def,
    (psiRL_sub_init_add_eventuallyEq hΨ hα₀ hα₁ hβ₀ hβ₁ hy₁ hy₂ ht).deriv_eq,
    deriv_fun_add (hd₁ t ht) (hd₂ t ht), smul_add]

/-- Scalar homogeneity of `IsRegPsiHilferDiff` on $C_{1 - \gamma; \Psi}([a, b]; E)$. -/
theorem isRegPsiHilferDiff_const_smul {Ψ : ℝ → ℝ} {α β a b : ℝ} {y : ℝ → E}
    (hΨ : IsPsiScale Ψ a b) (hα₀ : 0 < α) (hα₁ : α < 1) (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1)
    (hy : MemPsiWeightedContinuousOn Ψ (1 - hilferParam α β) a b y)
    (hd : IsRegPsiHilferDiff Ψ α β a b y) (c : ℝ) :
    IsRegPsiHilferDiff Ψ α β a b (fun s ↦ c • y s) := fun t ht ↦ by
  rw [psiRL_sub_init_const_smul_eq hΨ hα₀ hα₁ hβ₀ hβ₁ hy c]
  exact (hd t ht).const_smul c

/-- Scalar homogeneity of `regPsiHilferDeriv` on $(a, b)$. -/
theorem regPsiHilferDeriv_const_smul {Ψ : ℝ → ℝ} {α β a b t : ℝ} {y : ℝ → E}
    (hΨ : IsPsiScale Ψ a b) (hα₀ : 0 < α) (hα₁ : α < 1) (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1)
    (hy : MemPsiWeightedContinuousOn Ψ (1 - hilferParam α β) a b y) (c : ℝ) :
    regPsiHilferDeriv Ψ α β a (fun s ↦ c • y s) t = c • regPsiHilferDeriv Ψ α β a y t := by
  rw [regPsiHilferDeriv_def, regPsiHilferDeriv_def,
    psiRL_sub_init_const_smul_eq hΨ hα₀ hα₁ hβ₀ hβ₁ hy c, deriv_const_smul_field, smul_comm]

/-- Subtractivity of `IsRegPsiHilferDiff` on $C_{1 - \gamma; \Psi}([a, b]; E)$. -/
theorem isRegPsiHilferDiff_sub {Ψ : ℝ → ℝ} {α β a b : ℝ} {y₁ y₂ : ℝ → E}
    (hΨ : IsPsiScale Ψ a b) (hα₀ : 0 < α) (hα₁ : α < 1) (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1)
    (hy₁ : MemPsiWeightedContinuousOn Ψ (1 - hilferParam α β) a b y₁)
    (hy₂ : MemPsiWeightedContinuousOn Ψ (1 - hilferParam α β) a b y₂)
    (hd₁ : IsRegPsiHilferDiff Ψ α β a b y₁) (hd₂ : IsRegPsiHilferDiff Ψ α β a b y₂) :
    IsRegPsiHilferDiff Ψ α β a b (fun s ↦ y₁ s - y₂ s) := by
  have hsub : (fun s ↦ y₁ s - y₂ s) = fun s ↦ y₁ s + (-1 : ℝ) • y₂ s := by
    ext s; simp [sub_eq_add_neg]
  rw [hsub]
  exact isRegPsiHilferDiff_add hΨ hα₀ hα₁ hβ₀ hβ₁ hy₁ (hy₂.smul (-1)) hd₁
    (isRegPsiHilferDiff_const_smul hΨ hα₀ hα₁ hβ₀ hβ₁ hy₂ hd₂ (-1))

/-- Subtractivity of `regPsiHilferDeriv` on $(a, b)$. -/
theorem regPsiHilferDeriv_sub {Ψ : ℝ → ℝ} {α β a b t : ℝ} {y₁ y₂ : ℝ → E}
    (hΨ : IsPsiScale Ψ a b) (hα₀ : 0 < α) (hα₁ : α < 1) (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1)
    (hy₁ : MemPsiWeightedContinuousOn Ψ (1 - hilferParam α β) a b y₁)
    (hy₂ : MemPsiWeightedContinuousOn Ψ (1 - hilferParam α β) a b y₂)
    (hd₁ : IsRegPsiHilferDiff Ψ α β a b y₁) (hd₂ : IsRegPsiHilferDiff Ψ α β a b y₂)
    (ht : t ∈ Ioo a b) :
    regPsiHilferDeriv Ψ α β a (fun s ↦ y₁ s - y₂ s) t =
      regPsiHilferDeriv Ψ α β a y₁ t - regPsiHilferDeriv Ψ α β a y₂ t := by
  have hsub : (fun s ↦ y₁ s - y₂ s) = fun s ↦ y₁ s + (-1 : ℝ) • y₂ s := by
    ext s; simp [sub_eq_add_neg]
  rw [hsub, regPsiHilferDeriv_add hΨ hα₀ hα₁ hβ₀ hβ₁ hy₁ (hy₂.smul (-1)) hd₁
    (isRegPsiHilferDiff_const_smul hΨ hα₀ hα₁ hβ₀ hβ₁ hy₂ hd₂ (-1)) ht,
    regPsiHilferDeriv_const_smul hΨ hα₀ hα₁ hβ₀ hβ₁ hy₂ (-1)]
  simp [sub_eq_add_neg]

private lemma tendsto_psiRL_one_sub_alpha_sub_init [CompleteSpace E]
    {Ψ : ℝ → ℝ} {α β a b : ℝ} {y : ℝ → E}
    (hΨ : IsPsiScale Ψ a b) (hα₀ : 0 < α) (hα₁ : α < 1) (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1)
    (hy : MemPsiWeightedContinuousOn Ψ (1 - hilferParam α β) a b y) :
    Tendsto
      (psiRiemannLiouvilleIntegral Ψ (1 - α) a
        (fun s ↦ y s -
          ((Ψ s - Ψ a) ^ (hilferParam α β - 1) / Real.Gamma (hilferParam α β)) •
            psiRLInitVal Ψ α β a y))
      (𝓝[>] a) (𝓝 0) := by
  set γ := hilferParam α β
  set y₀ := psiRLInitVal Ψ α β a y
  set z : ℝ → E := fun s ↦ y s - ((Ψ s - Ψ a) ^ (γ - 1) / Real.Gamma γ) • y₀
  have hγ_pos : 0 < γ := hilferParam_pos hα₀ hα₁.le hβ₀
  have h1γ_lt : 1 - γ < 1 := by linarith
  have hz_mem : MemPsiWeightedContinuousOn Ψ (1 - γ) a b z :=
    hy.sub (memPsiWeightedContinuousOn_sub_init_kernel hΨ y₀)
  have h1α_pos : 0 < 1 - α := sub_pos.mpr hα₁
  rcases hβ₀.eq_or_lt with rfl | hβ_pos
  · have hγα : γ = α := by simp [γ, hilferParam_def]
    have ht_y := tendsto_unitalPsiRiemannLiouvilleIntegral_psiRLInitVal hΨ hα₀ hα₁ le_rfl hβ₁ hy
    have hty' : Tendsto (psiRiemannLiouvilleIntegral Ψ (1 - α) a y) (𝓝[>] a) (𝓝 y₀) := by
      refine ht_y.congr fun t ↦ ?_
      change unitalPsiRiemannLiouvilleIntegral Ψ (1 - γ) a y t = _
      rw [hγα, unitalPsiRiemannLiouvilleIntegral_of_pos h1α_pos]
    have h1 : Tendsto (fun t ↦ psiRiemannLiouvilleIntegral Ψ (1 - α) a y t - y₀)
        (𝓝[>] a) (𝓝 0) := by
      have hsub := hty'.sub (tendsto_const_nhds (x := y₀))
      rwa [sub_self] at hsub
    refine h1.congr' ?_
    filter_upwards [Ioc_mem_nhdsGT hΨ.lt] with t ht
    have hinit_mem := memPsiWeightedContinuousOn_sub_init_kernel (α := α) (β := 0) hΨ y₀
    change psiRiemannLiouvilleIntegral Ψ (1 - α) a y t - y₀ =
      psiRiemannLiouvilleIntegral Ψ (1 - α) a z t
    rw [psiRiemannLiouvilleIntegral_sub
      (psiRiemannLiouvilleIntegrable_of_memPsiWeightedContinuousOn hΨ h1α_pos h1γ_lt hy
        (Ioc_subset_Icc_self ht))
      (psiRiemannLiouvilleIntegrable_of_memPsiWeightedContinuousOn hΨ h1α_pos h1γ_lt hinit_mem
        (Ioc_subset_Icc_self ht))]
    congr 1
    rw [psiRiemannLiouvilleIntegral_eq_riemannLiouvilleIntegral_comp_invFun hΨ
      (Ioc_subset_Icc_self ht)]
    have hcongr : riemannLiouvilleIntegral (1 - α) (Ψ a)
        ((fun s ↦ ((Ψ s - Ψ a) ^ (γ - 1) / Real.Gamma γ) • y₀) ∘ IsPsiScale.invFun Ψ a b)
        (Ψ t) =
        riemannLiouvilleIntegral (1 - α) (Ψ a)
          (fun u ↦ ((u - Ψ a) ^ (α - 1) / Real.Gamma α) • y₀) (Ψ t) := by
      refine riemannLiouvilleIntegral_congr fun u hu ↦ ?_
      have hu_cc : u ∈ Icc (Ψ a) (Ψ b) :=
        ⟨hu.1.le, hu.2.le.trans (hΨ.strictMonoOn.monotoneOn (Ioc_subset_Icc_self ht)
          ⟨hΨ.lt.le, le_rfl⟩ ht.2)⟩
      simp only [Function.comp_apply, hΨ.apply_invFun hu_cc, hγα]
    rw [hcongr]
    exact (riemannLiouvilleIntegral_sub_rpow_div_gamma_smul hα₀ h1α_pos
      (hΨ.strictMonoOn ⟨le_rfl, hΨ.lt.le⟩ (Ioc_subset_Icc_self ht) ht.1) y₀).symm
  · have hlt : 1 - γ < 1 - α := by
      have : α < γ := by dsimp only [γ]; rw [hilferParam_def]; nlinarith
      linarith
    have hcont := continuousOn_Icc_psiRiemannLiouvilleIntegral_of_lt hΨ h1α_pos h1γ_lt hlt hz_mem
    have hval0 : psiRiemannLiouvilleIntegral Ψ (1 - α) a z a = 0 :=
      psiRiemannLiouvilleIntegral_same Ψ (1 - α) a z
    rw [← hval0]
    exact (hcont a ⟨le_rfl, hΨ.lt.le⟩).mono_left
      (nhdsWithin_le_iff.mpr (mem_of_superset (Ioc_mem_nhdsGT hΨ.lt) Ioc_subset_Icc_self))

/-- **Left-inversion for the regularized $\Psi$-Hilfer derivative**: for any
$y \in C_{1 - \gamma; \Psi}([a, b]; E)$ with `IsRegPsiHilferDiff Ψ α β a b y` whose regularized
derivative agrees on $(a, b)$ with some $d \in C_{\omega; \Psi}([a, b]; E)$ ($\omega < 1$), every
$t \in (a, b]$ satisfies
$$
  (I_{a^+}^{\alpha; \Psi} d)(t)
  = y(t) - \frac{(\Psi(t) - \Psi(a))^{\gamma - 1}}{\Gamma(\gamma)} \bullet
    \mathrm{psiRLInitVal}\,\Psi\,\alpha\,\beta\,a\,y.
$$ -/
theorem psiRiemannLiouvilleIntegral_regPsiHilferDeriv_eq_sub [CompleteSpace E]
    {Ψ : ℝ → ℝ} {α β ω a b t : ℝ} {y d : ℝ → E}
    (hΨ : IsPsiScale Ψ a b) (hα₀ : 0 < α) (hα₁ : α < 1) (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1)
    (hω : ω < 1)
    (hy : MemPsiWeightedContinuousOn Ψ (1 - hilferParam α β) a b y)
    (hdiff : IsRegPsiHilferDiff Ψ α β a b y)
    (hd : MemPsiWeightedContinuousOn Ψ ω a b d)
    (hdeq : EqOn (regPsiHilferDeriv Ψ α β a y) d (Ioo a b))
    (ht : t ∈ Ioc a b) :
    psiRiemannLiouvilleIntegral Ψ α a d t =
      y t - ((Ψ t - Ψ a) ^ (hilferParam α β - 1) / Real.Gamma (hilferParam α β)) •
        psiRLInitVal Ψ α β a y := by
  set γ := hilferParam α β
  set y₀ := psiRLInitVal Ψ α β a y
  set z : ℝ → E := fun s ↦ y s - ((Ψ s - Ψ a) ^ (γ - 1) / Real.Gamma γ) • y₀
  set μ := max (1 - γ) ω
  have hγ_pos : 0 < γ := hilferParam_pos hα₀ hα₁.le hβ₀
  have hμ_lt : μ < 1 := max_lt (by linarith) hω
  have hz_mem : MemPsiWeightedContinuousOn Ψ (1 - γ) a b z :=
    hy.sub (memPsiWeightedContinuousOn_sub_init_kernel hΨ y₀)
  have hI_mem : MemPsiWeightedContinuousOn Ψ ω a b (psiRiemannLiouvilleIntegral Ψ α a d) :=
    memPsiWeightedContinuousOn_psiRiemannLiouvilleIntegral hΨ hα₀ hω hd
  refine eqOn_Ioc_of_eqOn_Ioo_of_memPsiWeightedContinuousOn hΨ hI_mem hz_mem ?_ ht
  intro s hs
  have hz_μ : MemWeightedContinuousOn μ (Ψ a) (Ψ b) (z ∘ IsPsiScale.invFun Ψ a b) :=
    ((memPsiWeightedContinuousOn_iff_comp_invFun hΨ).mp hz_mem).mono_weight (le_max_left _ _)
  have heq_I : ∀ r ∈ Ioo a b,
      psiRiemannLiouvilleIntegral Ψ (1 - α) a z r =
        riemannLiouvilleIntegral (1 - α) (Ψ a) (z ∘ IsPsiScale.invFun Ψ a b) (Ψ r) :=
    fun r hr ↦ psiRiemannLiouvilleIntegral_eq_riemannLiouvilleIntegral_comp_invFun hΨ
      (Ioo_subset_Icc_self hr)
  have hdiff_w : ∀ w ∈ Ioo (Ψ a) (Ψ b),
      DifferentiableAt ℝ
        (riemannLiouvilleIntegral (1 - α) (Ψ a) (z ∘ IsPsiScale.invFun Ψ a b)) w :=
    (differentiableAt_iff_comp_invFun hΨ heq_I).mp hdiff
  have hreg_w_eq : EqOn (d ∘ IsPsiScale.invFun Ψ a b)
      (riemannLiouvilleDeriv α (Ψ a) (z ∘ IsPsiScale.invFun Ψ a b)) (Ioo (Ψ a) (Ψ b)) := by
    intro w hw
    have hr := hΨ.invFun_mem_Ioo ⟨hΨ.lt.le, le_rfl⟩ hw
    have hΨr := hΨ.apply_invFun (Ioo_subset_Icc_self hw)
    rw [Function.comp_apply, ← hdeq hr, regPsiHilferDeriv_def, riemannLiouvilleDeriv_def]
    simpa [hΨr, z, γ, y₀] using inv_deriv_smul_deriv_eq_deriv_comp_invFun hΨ hr heq_I (hdiff _ hr)
  have hΨs_oo : Ψ s ∈ Ioo (Ψ a) (Ψ b) :=
    hΨ.image_Ioo ⟨hΨ.lt.le, le_rfl⟩ ▸ mem_image_of_mem Ψ hs
  set w' := (Ψ s + Ψ b) / 2
  have hw'_gt : Ψ s < w' := by dsimp only [w']; linarith [hΨs_oo.2]
  have hw'_lt : w' < Ψ b := by dsimp only [w']; linarith [hΨs_oo.2]
  have hsub_oc : Ioc (Ψ a) w' ⊆ Ioo (Ψ a) (Ψ b) := fun u hu ↦ ⟨hu.1, hu.2.trans_lt hw'_lt⟩
  have hderiv_w : MemWeightedContinuousOn μ (Ψ a) w'
      (riemannLiouvilleDeriv α (Ψ a) (z ∘ IsPsiScale.invFun Ψ a b)) := by
    have h1 : MemWeightedContinuousOn μ (Ψ a) w' (d ∘ IsPsiScale.invFun Ψ a b) :=
      (((memPsiWeightedContinuousOn_iff_comp_invFun hΨ).mp hd).mono_weight
        (le_max_right _ _)).mono_interval hw'_lt.le
    exact h1.congr fun u hu ↦ hreg_w_eq (hsub_oc hu)
  have hlim_w : Tendsto (riemannLiouvilleIntegral (1 - α) (Ψ a) (z ∘ IsPsiScale.invFun Ψ a b))
      (𝓝[>] (Ψ a)) (𝓝 0) := by
    have ht0 := tendsto_psiRL_one_sub_alpha_sub_init hΨ hα₀ hα₁ hβ₀ hβ₁ hy
    rw [hΨ.tendsto_nhdsGT_iff_comp_invFun] at ht0
    refine ht0.congr' ?_
    filter_upwards [Ioc_mem_nhdsGT hΨ.map_lt] with u hu
    have hu_cc := Ioc_subset_Icc_self hu
    change psiRiemannLiouvilleIntegral Ψ (1 - α) a z (IsPsiScale.invFun Ψ a b u) = _
    rw [psiRiemannLiouvilleIntegral_eq_riemannLiouvilleIntegral_comp_invFun hΨ
      (hΨ.invFun_mem_Icc hu_cc), hΨ.apply_invFun hu_cc]
  have hinv := riemannLiouvilleIntegral_riemannLiouvilleDeriv_of_tendsto hα₀ hα₁ hμ_lt
    (hz_μ.mono_interval hw'_lt.le)
    (fun w hw ↦ hdiff_w w ⟨hw.1, hw.2.trans hw'_lt⟩)
    hderiv_w hlim_w ⟨hΨs_oo.1, hw'_gt.le⟩
  rw [psiRiemannLiouvilleIntegral_eq_riemannLiouvilleIntegral_comp_invFun hΨ
    (Ioo_subset_Icc_self hs)]
  have hcongr : riemannLiouvilleIntegral α (Ψ a) (d ∘ IsPsiScale.invFun Ψ a b) (Ψ s) =
      riemannLiouvilleIntegral α (Ψ a)
        (riemannLiouvilleDeriv α (Ψ a) (z ∘ IsPsiScale.invFun Ψ a b)) (Ψ s) := by
    refine riemannLiouvilleIntegral_congr fun u hu ↦ ?_
    exact hreg_w_eq ⟨hu.1, hu.2.trans hΨs_oo.2⟩
  rw [hcongr, hinv]
  simp only [smul_zero, sub_zero, Function.comp_apply, hΨ.invFun_apply (Ioo_subset_Icc_self hs), z]

/-- **Exact equivalence between `IsPsiHilferVolterraSolution` and regularized $\Psi$-Hilfer
differential equations** on $C_{1 - \gamma; \Psi}([a, b]; E)$: no extra smoothness beyond
$y, f(\cdot, y(\cdot)) \in C_{1 - \gamma; \Psi}([a, b]; E)$ is required. -/
theorem isPsiHilferVolterraSolution_iff_regPsiHilferDeriv [CompleteSpace E]
    {Ψ : ℝ → ℝ} {α β a b : ℝ} {f : ℝ × E → E} {y_a : E} {y : ℝ → E}
    (hΨ : IsPsiScale Ψ a b) (hα₀ : 0 < α) (hα₁ : α < 1) (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1)
    (hy : MemPsiWeightedContinuousOn Ψ (1 - hilferParam α β) a b y)
    (hfy : MemPsiWeightedContinuousOn Ψ (1 - hilferParam α β) a b (fun t ↦ f (t, y t))) :
    IsPsiHilferVolterraSolution Ψ α β a b f y_a y ↔
      IsRegPsiHilferDiff Ψ α β a b y ∧
        (∀ t ∈ Ioo a b, regPsiHilferDeriv Ψ α β a y t = f (t, y t)) ∧
        psiRLInitVal Ψ α β a y = y_a := by
  set γ := hilferParam α β
  have h1α_pos : 0 < 1 - α := sub_pos.mpr hα₁
  have h1γ_lt : 1 - γ < 1 := by linarith [hilferParam_pos hα₀ hα₁.le hβ₀]
  constructor
  · intro hvolt
    have htend := tendsto_unitalPsiRiemannLiouvilleIntegral_of_isPsiHilferVolterraSolution
      hΨ hα₀ hα₁ hβ₀ hβ₁ hfy hvolt
    have hinit : psiRLInitVal Ψ α β a y = y_a := psiRLInitVal_eq_of_tendsto htend
    have hI_eq : ∀ r ∈ Ioo a b,
        psiRiemannLiouvilleIntegral Ψ (1 - α) a
          (fun s ↦ y s - ((Ψ s - Ψ a) ^ (γ - 1) / Real.Gamma γ) • psiRLInitVal Ψ α β a y) r =
          ∫ s in a..r, deriv Ψ s • f (s, y s) := by
      intro r hr
      have hr_cc := Ioo_subset_Icc_self hr
      have hcongr : psiRiemannLiouvilleIntegral Ψ (1 - α) a
          (fun s ↦ y s - ((Ψ s - Ψ a) ^ (γ - 1) / Real.Gamma γ) • psiRLInitVal Ψ α β a y) r =
          psiRiemannLiouvilleIntegral Ψ (1 - α) a
            (psiRiemannLiouvilleIntegral Ψ α a (fun η ↦ f (η, y η))) r := by
        refine psiRiemannLiouvilleIntegral_congr fun s hs ↦ ?_
        have hs_oc : s ∈ Ioc a b := ⟨hs.1, hs.2.le.trans hr.2.le⟩
        rw [hinit, isPsiHilferVolterraSolution_iff.mp hvolt s hs_oc, add_sub_cancel_left]
      rw [hcongr,
        psiRiemannLiouvilleIntegral_comp_of_memPsiWeightedContinuousOn hΨ h1α_pos hα₀ h1γ_lt hfy
          hr_cc,
        sub_add_cancel, psiRiemannLiouvilleIntegral_def, Real.Gamma_one,
        intervalIntegral.integral_of_le hr.1.le, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
      simp only [sub_self, Real.rpow_zero, mul_one, div_one]
    have hcont_g : ContinuousOn (fun s ↦ deriv Ψ s • f (s, y s)) (Ioc a b) :=
      (hΨ.continuousOn_deriv.mono Ioc_subset_Icc_self).smul (hfy.continuousOn_Ioc hΨ)
    have hint_g :
        ∀ r ∈ Ioo a b, IntervalIntegrable (fun s ↦ deriv Ψ s • f (s, y s)) volume a r := by
      intro r hr
      have hr_cc := Ioo_subset_Icc_self hr
      have hrl := psiRiemannLiouvilleIntegrable_of_memPsiWeightedContinuousOn hΨ zero_lt_one h1γ_lt
        hfy hr_cc
      rw [psiRiemannLiouvilleIntegrable_iff] at hrl
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hr.1.le]
      refine hrl.congr_fun (fun s _ ↦ ?_) measurableSet_Ioo
      simp only [sub_self, Real.rpow_zero, mul_one, Real.Gamma_one, div_one]
    have hhas : ∀ t ∈ Ioo a b,
        HasDerivAt
          (psiRiemannLiouvilleIntegral Ψ (1 - α) a
            (fun s ↦ y s - ((Ψ s - Ψ a) ^ (γ - 1) / Real.Gamma γ) • psiRLInitVal Ψ α β a y))
          (deriv Ψ t • f (t, y t)) t := by
      intro t ht
      have hd := intervalIntegral.integral_hasDerivAt_right (hint_g t ht)
        ((hcont_g.mono Ioo_subset_Ioc_self).stronglyMeasurableAtFilter isOpen_Ioo t ht)
        (hcont_g.continuousAt (Ioc_mem_nhds ht.1 ht.2))
      refine hd.congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Ioo.mem_nhds ht] with r hr
      exact hI_eq r hr
    refine ⟨fun t ht ↦ (hhas t ht).differentiableAt, fun t ht ↦ ?_, hinit⟩
    rw [regPsiHilferDeriv_def, (hhas t ht).deriv, smul_smul,
      inv_mul_cancel₀ (hΨ.deriv_pos t (Ioo_subset_Icc_self ht)).ne', one_smul]
  · rintro ⟨hdiff, heq, hinit⟩
    rw [isPsiHilferVolterraSolution_iff]
    intro t ht
    have hinv := psiRiemannLiouvilleIntegral_regPsiHilferDeriv_eq_sub hΨ hα₀ hα₁ hβ₀ hβ₁ h1γ_lt
      hy hdiff hfy heq ht
    rw [hinit] at hinv
    exact eq_add_of_sub_eq' hinv.symm

/-- **Agreement with classical `PaperLib.MeasureTheory.psiHilferDeriv`**: on every classically
$\Psi$-Hilfer differentiable function in $C_{1 - \gamma; \Psi}^{\alpha, \beta}([a, b]; E)$,
`IsRegPsiHilferDiff` holds and `regPsiHilferDeriv` equals `psiHilferDeriv` everywhere on
$(a, b)$. -/
theorem regPsiHilferDeriv_eq_psiHilferDeriv [CompleteSpace E]
    {Ψ : ℝ → ℝ} {α β ω a b : ℝ} {y : ℝ → E}
    (hΨ : IsPsiScale Ψ a b) (hα₀ : 0 < α) (hα₁ : α < 1) (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1)
    (hω : ω < 1)
    (hy : MemPsiWeightedHilferSpace Ψ α β a b y)
    (hdiff : ∀ s ∈ Ioo a b,
      DifferentiableAt ℝ (unitalPsiRiemannLiouvilleIntegral Ψ (1 - hilferParam α β) a y) s)
    (hd_mem : ∃ d, MemPsiWeightedContinuousOn Ψ ω a b d ∧
      EqOn (fun s ↦ (deriv Ψ s)⁻¹ •
        deriv (unitalPsiRiemannLiouvilleIntegral Ψ (1 - hilferParam α β) a y) s) d (Ioo a b)) :
    IsRegPsiHilferDiff Ψ α β a b y ∧
      ∀ t ∈ Ioo a b, regPsiHilferDeriv Ψ α β a y t = psiHilferDeriv Ψ α β a y t := by
  have hy' := memPsiWeightedHilferSpace_iff.mp hy
  have htend := tendsto_unitalPsiRiemannLiouvilleIntegral_psiRLInitVal hΨ hα₀ hα₁ hβ₀ hβ₁ hy'.1
  have hvolt : IsPsiHilferVolterraSolution Ψ α β a b (fun p ↦ psiHilferDeriv Ψ α β a y p.1)
      (psiRLInitVal Ψ α β a y) y := by
    rw [isPsiHilferVolterraSolution_iff]
    intro t ht
    have hinv := psiRiemannLiouvilleIntegral_psiHilferDeriv_eq_sub hΨ hα₀ hα₁ hβ₀ hβ₁ hω hy hdiff
      hd_mem htend ht
    exact eq_add_of_sub_eq' hinv.symm
  have heq :=
    (isPsiHilferVolterraSolution_iff_regPsiHilferDeriv hΨ hα₀ hα₁ hβ₀ hβ₁ hy'.1 hy'.2).mp hvolt
  exact ⟨heq.1, heq.2.1⟩

/-- For type $\beta = 0$ (the $\Psi$-Riemann–Liouville case), `regPsiHilferDeriv` equals
`psiHilferDeriv` on $(a, b)$ whenever $y \in C_{1 - \alpha; \Psi}([a, b]; E)$. -/
theorem regPsiHilferDeriv_zero_type [CompleteSpace E]
    {Ψ : ℝ → ℝ} {α a b t : ℝ} {y : ℝ → E}
    (hΨ : IsPsiScale Ψ a b) (hα₀ : 0 < α) (hα₁ : α < 1)
    (hy : MemPsiWeightedContinuousOn Ψ (1 - α) a b y) (ht : t ∈ Ioo a b) :
    regPsiHilferDeriv Ψ α 0 a y t = psiHilferDeriv Ψ α 0 a y t := by
  have h1α_pos : 0 < 1 - α := sub_pos.mpr hα₁
  have h1α_lt : 1 - α < 1 := by linarith
  have hinit_mem := memPsiWeightedContinuousOn_sub_init_kernel (α := α) (β := 0) hΨ
    (psiRLInitVal Ψ α 0 a y)
  have hev : psiRiemannLiouvilleIntegral Ψ (1 - α) a
      (fun s ↦ y s - ((Ψ s - Ψ a) ^ (hilferParam α 0 - 1) / Real.Gamma (hilferParam α 0)) •
        psiRLInitVal Ψ α 0 a y) =ᶠ[𝓝 t]
      fun r ↦ psiRiemannLiouvilleIntegral Ψ (1 - α) a y r - psiRLInitVal Ψ α 0 a y := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with r hr
    have hr_cc := Ioo_subset_Icc_self hr
    rw [psiRiemannLiouvilleIntegral_sub
      (psiRiemannLiouvilleIntegrable_of_memPsiWeightedContinuousOn hΨ h1α_pos h1α_lt hy hr_cc)
      (psiRiemannLiouvilleIntegrable_of_memPsiWeightedContinuousOn hΨ h1α_pos h1α_lt
        (by simpa [hilferParam_def] using hinit_mem) hr_cc)]
    congr 1
    rw [psiRiemannLiouvilleIntegral_eq_riemannLiouvilleIntegral_comp_invFun hΨ hr_cc]
    have hcongr : riemannLiouvilleIntegral (1 - α) (Ψ a)
        ((fun s ↦ ((Ψ s - Ψ a) ^ (hilferParam α 0 - 1) / Real.Gamma (hilferParam α 0)) •
          psiRLInitVal Ψ α 0 a y) ∘ IsPsiScale.invFun Ψ a b) (Ψ r) =
        riemannLiouvilleIntegral (1 - α) (Ψ a)
          (fun u ↦ ((u - Ψ a) ^ (α - 1) / Real.Gamma α) • psiRLInitVal Ψ α 0 a y) (Ψ r) := by
      refine riemannLiouvilleIntegral_congr fun u hu ↦ ?_
      have hu_cc : u ∈ Icc (Ψ a) (Ψ b) :=
        ⟨hu.1.le, hu.2.le.trans (hΨ.strictMonoOn.monotoneOn hr_cc ⟨hΨ.lt.le, le_rfl⟩ hr.2.le)⟩
      simp only [Function.comp_apply, hΨ.apply_invFun hu_cc, hilferParam_def, zero_mul, add_zero]
    rw [hcongr]
    exact riemannLiouvilleIntegral_sub_rpow_div_gamma_smul hα₀ h1α_pos
      (hΨ.strictMonoOn ⟨le_rfl, hΨ.lt.le⟩ hr_cc hr.1) _
  rw [regPsiHilferDeriv_def, psiHilferDeriv_def, hev.deriv_eq, deriv_sub_const, zero_mul,
    unitalPsiRiemannLiouvilleIntegral_zero_order, sub_zero, one_mul]
  have hev2 : psiRiemannLiouvilleIntegral Ψ (1 - α) a y =ᶠ[𝓝 t]
      unitalPsiRiemannLiouvilleIntegral Ψ (1 - α) a y :=
    Eventually.of_forall fun r ↦ (unitalPsiRiemannLiouvilleIntegral_of_pos h1α_pos a y r).symm
  rw [hev2.deriv_eq]

/-- Power rule for `regPsiHilferDeriv` and `IsRegPsiHilferDiff` on $(\Psi(t) - \Psi(a))^\delta$
for every $\delta > 0$:
$$
  D_{a^+; \mathrm{reg}}^{\alpha, \beta; \Psi} \bigl((\Psi - \Psi(a))^\delta\bigr)(t)
  = \frac{\Gamma(\delta + 1)}{\Gamma(\delta + 1 - \alpha)} (\Psi(t) - \Psi(a))^{\delta - \alpha}.
$$ -/
theorem isRegPsiHilferDiff_sub_rpow_and_eq {Ψ : ℝ → ℝ} {α β δ a b : ℝ}
    (hΨ : IsPsiScale Ψ a b) (hα₀ : 0 < α) (hα₁ : α < 1) (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1)
    (hδ : 0 < δ) :
    IsRegPsiHilferDiff Ψ α β a b (fun s ↦ (Ψ s - Ψ a) ^ δ) ∧
      ∀ t ∈ Ioo a b,
        regPsiHilferDeriv Ψ α β a (fun s ↦ (Ψ s - Ψ a) ^ δ) t =
          Real.Gamma (δ + 1) / Real.Gamma (δ + 1 - α) * (Ψ t - Ψ a) ^ (δ - α) := by
  have hγ_le : hilferParam α β ≤ 1 := hilferParam_le_one hα₁.le hβ₁
  have hinit : psiRLInitVal Ψ α β a (fun s ↦ (Ψ s - Ψ a) ^ δ) = 0 := by
    have h1 := psiRLInitVal_sub_rpow_eq_zero (δ := δ + 1) hΨ hα₀ hα₁ hβ₀ hβ₁ (by linarith)
    simpa [add_sub_cancel_right] using h1
  have h1α_pos : 0 < 1 - α := sub_pos.mpr hα₁
  have hδ1_pos : 0 < δ + 1 := by linarith
  have hev_all : ∀ r ∈ Ioo a b,
      psiRiemannLiouvilleIntegral Ψ (1 - α) a
        (fun s ↦ (Ψ s - Ψ a) ^ δ -
          ((Ψ s - Ψ a) ^ (hilferParam α β - 1) / Real.Gamma (hilferParam α β)) •
            psiRLInitVal Ψ α β a (fun u ↦ (Ψ u - Ψ a) ^ δ)) r =
        Real.Gamma (δ + 1) / Real.Gamma (1 - α + (δ + 1)) *
          (Ψ r - Ψ a) ^ (1 - α + (δ + 1) - 1) := by
    intro r hr
    simp only [hinit, smul_zero, sub_zero]
    have hpr := psiRiemannLiouvilleIntegral_sub_rpow hΨ h1α_pos hδ1_pos (Ioo_subset_Ioc_self hr)
    simpa only [add_sub_cancel_right] using hpr
  have hhas : ∀ t ∈ Ioo a b,
      HasDerivAt
        (psiRiemannLiouvilleIntegral Ψ (1 - α) a
          (fun s ↦ (Ψ s - Ψ a) ^ δ -
            ((Ψ s - Ψ a) ^ (hilferParam α β - 1) / Real.Gamma (hilferParam α β)) •
              psiRLInitVal Ψ α β a (fun u ↦ (Ψ u - Ψ a) ^ δ)))
        (deriv Ψ t * (Real.Gamma (δ + 1) / Real.Gamma (δ + 1 - α) *
          (Ψ t - Ψ a) ^ (δ - α))) t := by
    intro t ht
    have hpos : 0 < Ψ t - Ψ a :=
      sub_pos.mpr (hΨ.strictMonoOn ⟨le_rfl, hΨ.lt.le⟩ (Ioo_subset_Icc_self ht) ht.1)
    have hsub : HasDerivAt (fun r ↦ Ψ r - Ψ a) (deriv Ψ t) t :=
      (hΨ.hasDerivAt_of_mem_Ioo ht).sub_const (Ψ a)
    have hrpow : HasDerivAt (fun r ↦ (Ψ r - Ψ a) ^ (1 - α + (δ + 1) - 1))
        (deriv Ψ t * (1 - α + (δ + 1) - 1) * (Ψ t - Ψ a) ^ ((1 - α + (δ + 1) - 1) - 1)) t :=
      hsub.rpow_const (Or.inl hpos.ne')
    have hmul := hrpow.const_mul (Real.Gamma (δ + 1) / Real.Gamma (1 - α + (δ + 1)))
    have hG_rec : Real.Gamma (1 - α + (δ + 1)) = (δ + 1 - α) * Real.Gamma (δ + 1 - α) := by
      have h1 : 1 - α + (δ + 1) = (δ + 1 - α) + 1 := by ring
      rw [h1, Real.Gamma_add_one (by linarith : δ + 1 - α ≠ 0)]
    have hcoeff : Real.Gamma (δ + 1) / Real.Gamma (1 - α + (δ + 1)) *
        (deriv Ψ t * (1 - α + (δ + 1) - 1) * (Ψ t - Ψ a) ^ ((1 - α + (δ + 1) - 1) - 1)) =
        deriv Ψ t * (Real.Gamma (δ + 1) / Real.Gamma (δ + 1 - α) * (Ψ t - Ψ a) ^ (δ - α)) := by
      rw [hG_rec, show (1 - α + (δ + 1) - 1) - 1 = δ - α by ring,
        show 1 - α + (δ + 1) - 1 = δ + 1 - α by ring]
      have hne : δ + 1 - α ≠ 0 := by linarith
      field_simp [hne]
    rw [hcoeff] at hmul
    exact hmul.congr_of_eventuallyEq (eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht) hev_all)
  refine ⟨fun t ht ↦ (hhas t ht).differentiableAt, fun t ht ↦ ?_⟩
  rw [regPsiHilferDeriv_def, (hhas t ht).deriv, smul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ (hΨ.deriv_pos t (Ioo_subset_Icc_self ht)).ne', one_mul]

/-- Agreement of `psiHilferDeriv` and `regPsiHilferDeriv` on $(\Psi(t) - \Psi(a))^\delta$ for
every $\delta > 0$, proving the explicit power rule for classical
`PaperLib.MeasureTheory.psiHilferDeriv`:
$$
  {}^H D_{a^+}^{\alpha, \beta; \Psi} \bigl((\Psi - \Psi(a))^\delta\bigr)(t)
  = \frac{\Gamma(\delta + 1)}{\Gamma(\delta + 1 - \alpha)} (\Psi(t) - \Psi(a))^{\delta - \alpha}.
$$ -/
theorem psiHilferDeriv_sub_rpow {Ψ : ℝ → ℝ} {α β δ a b t : ℝ}
    (hΨ : IsPsiScale Ψ a b) (hα₀ : 0 < α) (hα₁ : α < 1) (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1)
    (hδ : 0 < δ) (ht : t ∈ Ioo a b) :
    psiHilferDeriv Ψ α β a (fun s ↦ (Ψ s - Ψ a) ^ δ) t =
      Real.Gamma (δ + 1) / Real.Gamma (δ + 1 - α) * (Ψ t - Ψ a) ^ (δ - α) := by
  set γ := hilferParam α β
  have hγ_le : γ ≤ 1 := hilferParam_le_one hα₁.le hβ₁
  have h1γ_eq : (1 - β) * (1 - α) = 1 - γ := (one_sub_hilferParam α β).symm
  have hI_eq : ∀ r ∈ Ioo a b,
      unitalPsiRiemannLiouvilleIntegral Ψ ((1 - β) * (1 - α)) a (fun s ↦ (Ψ s - Ψ a) ^ δ) r =
        Real.Gamma (δ + 1) / Real.Gamma (1 - γ + (δ + 1)) *
          (Ψ r - Ψ a) ^ (1 - γ + (δ + 1) - 1) := by
    intro r hr
    rw [h1γ_eq]
    have hpr := unitalPsiRiemannLiouvilleIntegral_one_sub_hilferParam_sub_rpow
      (δ := δ + 1) hΨ hα₁ hβ₁ (by linarith) (Ioo_subset_Ioc_self hr)
    simpa only [add_sub_cancel_right] using hpr
  have hd_eq : ∀ r ∈ Ioo a b,
      (deriv Ψ r)⁻¹ • deriv (unitalPsiRiemannLiouvilleIntegral Ψ ((1 - β) * (1 - α)) a
          (fun s ↦ (Ψ s - Ψ a) ^ δ)) r =
        Real.Gamma (δ + 1) / Real.Gamma (1 - γ + δ) * (Ψ r - Ψ a) ^ (δ - γ) := by
    intro r hr
    have hpos : 0 < Ψ r - Ψ a :=
      sub_pos.mpr (hΨ.strictMonoOn ⟨le_rfl, hΨ.lt.le⟩ (Ioo_subset_Icc_self hr) hr.1)
    have hsub : HasDerivAt (fun u ↦ Ψ u - Ψ a) (deriv Ψ r) r :=
      (hΨ.hasDerivAt_of_mem_Ioo hr).sub_const (Ψ a)
    have hrpow : HasDerivAt (fun u ↦ (Ψ u - Ψ a) ^ (1 - γ + (δ + 1) - 1))
        (deriv Ψ r * (1 - γ + (δ + 1) - 1) * (Ψ r - Ψ a) ^ ((1 - γ + (δ + 1) - 1) - 1)) r :=
      hsub.rpow_const (Or.inl hpos.ne')
    have hmul := hrpow.const_mul (Real.Gamma (δ + 1) / Real.Gamma (1 - γ + (δ + 1)))
    have hG_rec : Real.Gamma (1 - γ + (δ + 1)) = (1 - γ + δ) * Real.Gamma (1 - γ + δ) := by
      have h1 : 1 - γ + (δ + 1) = (1 - γ + δ) + 1 := by ring
      rw [h1, Real.Gamma_add_one (by linarith : 1 - γ + δ ≠ 0)]
    have hhas : HasDerivAt (unitalPsiRiemannLiouvilleIntegral Ψ ((1 - β) * (1 - α)) a
          (fun s ↦ (Ψ s - Ψ a) ^ δ))
        (deriv Ψ r * (Real.Gamma (δ + 1) / Real.Gamma (1 - γ + δ) * (Ψ r - Ψ a) ^ (δ - γ))) r := by
      have hcoeff : Real.Gamma (δ + 1) / Real.Gamma (1 - γ + (δ + 1)) *
          (deriv Ψ r * (1 - γ + (δ + 1) - 1) * (Ψ r - Ψ a) ^ ((1 - γ + (δ + 1) - 1) - 1)) =
          deriv Ψ r * (Real.Gamma (δ + 1) / Real.Gamma (1 - γ + δ) * (Ψ r - Ψ a) ^ (δ - γ)) := by
        rw [hG_rec, show (1 - γ + (δ + 1) - 1) - 1 = δ - γ by ring,
          show 1 - γ + (δ + 1) - 1 = 1 - γ + δ by ring]
        have hne : 1 - γ + δ ≠ 0 := by linarith
        field_simp [hne]
      rw [hcoeff] at hmul
      exact hmul.congr_of_eventuallyEq (eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hr) hI_eq)
    rw [hhas.deriv, smul_eq_mul, ← mul_assoc,
      inv_mul_cancel₀ (hΨ.deriv_pos r (Ioo_subset_Icc_self hr)).ne', one_mul]
  rw [psiHilferDeriv_def]
  rcases hβ₀.eq_or_lt with rfl | hβ_pos
  · rw [zero_mul, unitalPsiRiemannLiouvilleIntegral_zero_order, hd_eq t ht]
    have hγα : γ = α := by simp [γ, hilferParam_def]
    rw [hγα, show 1 - α + δ = δ + 1 - α by ring]
  · have hβα : 0 < β * (1 - α) := mul_pos hβ_pos (sub_pos.mpr hα₁)
    rw [unitalPsiRiemannLiouvilleIntegral_of_pos hβα]
    have hcongr : psiRiemannLiouvilleIntegral Ψ (β * (1 - α)) a
        (fun s ↦ (deriv Ψ s)⁻¹ • deriv (unitalPsiRiemannLiouvilleIntegral Ψ ((1 - β) * (1 - α)) a
          (fun u ↦ (Ψ u - Ψ a) ^ δ)) s) t =
        psiRiemannLiouvilleIntegral Ψ (β * (1 - α)) a
          (fun s ↦ (Real.Gamma (δ + 1) / Real.Gamma (1 - γ + δ)) •
            (Ψ s - Ψ a) ^ ((1 - γ + δ) - 1)) t := by
      refine psiRiemannLiouvilleIntegral_congr fun s hs ↦ ?_
      rw [hd_eq s ⟨hs.1, hs.2.trans ht.2⟩, smul_eq_mul, show 1 - γ + δ - 1 = δ - γ by ring]
    rw [hcongr, psiRiemannLiouvilleIntegral_const_smul,
      psiRiemannLiouvilleIntegral_sub_rpow hΨ hβα (by linarith : 0 < 1 - γ + δ)
        (Ioo_subset_Ioc_self ht), smul_eq_mul]
    have hG : Real.Gamma (1 - γ + δ) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    have hexp1 : β * (1 - α) + (1 - γ + δ) = δ + 1 - α := by
      dsimp only [γ]; rw [hilferParam_def]; ring
    have hexp2 : δ + 1 - α - 1 = δ - α := by ring
    rw [hexp1, hexp2]
    field_simp [hG]

end RegPsiHilferDeriv

end PaperLib.MeasureTheory
