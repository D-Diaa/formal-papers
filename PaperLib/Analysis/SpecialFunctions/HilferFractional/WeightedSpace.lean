module

public import PaperLib.Analysis.SpecialFunctions.RiemannLiouville

/-!
# Power-Weighted Continuous and Differentiable Spaces for Fractional Calculus

Develops power-weighted continuous spaces $C_\mu([a, b]; E)$ and power-weighted $C^n$ spaces
$C_\mu^n([a, b]; E)$ on general real normed and Banach spaces $E$, together with weighted supremum
norms, Banach completeness of $C_\mu([a, b]; E)$, and mapping, boundedness, semigroup, injectivity,
and fractional Fundamental Theorem of Calculus properties of
`MeasureTheory.riemannLiouvilleIntegral` and `MeasureTheory.riemannLiouvilleDeriv`.

## Main declarations

- `MeasureTheory.riemannLiouvilleIntegral_eq_inv_gamma_smul_intervalIntegral`,
  `MeasureTheory.riemannLiouvilleIntegral_eq_div_integral`: interval-integral and quotient-kernel
  bridges for `MeasureTheory.riemannLiouvilleIntegral`.
- `MeasureTheory.MemWeightedContinuousOn`, `MeasureTheory.memWeightedContinuousOn_iff`,
  `MeasureTheory.continuousOn_Icc_iff_memWeightedContinuousOn_zero`,
  `MeasureTheory.MemWeightedContinuousOn.intervalIntegrable`,
  `MeasureTheory.exists_memWeightedContinuousOn`,
  `MeasureTheory.exists_not_memWeightedContinuousOn`: power-weighted continuous spaces
  $C_\mu([a, b]; E)$, closure, monotonicity, integrability, and `[Nontrivial]` witnesses.
- `MeasureTheory.weightedContinuousNorm`, `MeasureTheory.weightedContinuousNorm_def`,
  `MeasureTheory.weightedContinuousNorm_le_iff`,
  `MeasureTheory.weightedContinuousNorm_sub_eq_zero_iff_eqOn`,
  `MeasureTheory.weightedContinuousNorm_eq_sSup_Icc`,
  `MeasureTheory.exists_memWeightedContinuousOn_tendsto_of_cauchy`: weighted supremum norm,
  seminorm/metric axioms on $(a, b]$, and Banach completeness.
- `MeasureTheory.MemWeightedContDiffOn`, `MeasureTheory.weightedContDiffNorm`,
  `MeasureTheory.memWeightedContDiffOn_one_iff`: power-weighted $C^n$ spaces
  $C_\mu^n([a, b]; E)$ and their norms.
- `MeasureTheory.intervalIntegrable_sub_rpow_mul_sub_rpow`,
  `MeasureTheory.intervalIntegrable_rpow_smul_of_memWeightedContinuousOn`,
  `MeasureTheory.riemannLiouvilleIntegrable_of_memWeightedContinuousOn`,
  `MeasureTheory.norm_rpow_smul_riemannLiouvilleIntegral_le`,
  `MeasureTheory.memWeightedContinuousOn_riemannLiouvilleIntegral`,
  `MeasureTheory.weightedContinuousNorm_riemannLiouvilleIntegral_le`,
  `MeasureTheory.memWeightedContinuousOn_zero_riemannLiouvilleIntegral`,
  `MeasureTheory.weightedContinuousNorm_zero_riemannLiouvilleIntegral_le`,
  `MeasureTheory.continuousOn_Icc_riemannLiouvilleIntegral_of_lt`: boundedness and smoothing of
  $I_{a^+}^\alpha$ on $C_\mu([a, b]; E)$.
- `MeasureTheory.riemannLiouvilleIntegral_comp_of_memWeightedContinuousOn`,
  `MeasureTheory.eqOn_zero_of_riemannLiouvilleIntegral_eq_zero_of_memWeightedContinuousOn`,
  `MeasureTheory.riemannLiouvilleIntegral_riemannLiouvilleDeriv_of_tendsto`,
  `MeasureTheory.riemannLiouvilleIntegral_riemannLiouvilleDeriv_of_memWeightedContDiffOn`,
  `MeasureTheory.riemannLiouvilleIntegral_riemannLiouvilleDeriv_of_memWeightedContDiffOn_ext`:
  semigroup law, injectivity, and fractional Fundamental Theorem of Calculus on weighted spaces.

## Source correspondence

Foundational Layer 3 weighted-space and Riemann–Liouville operator theory supporting Hilfer
fractional calculus (extends `PaperLib.Analysis.SpecialFunctions.RiemannLiouville`).
-/

@[expose] public section

open Filter Set
open scoped Topology Interval

namespace MeasureTheory

private lemma nhdsGT_le_nhdsWithin_Icc {a b : ℝ} (hab : a < b) : 𝓝[>] a ≤ 𝓝[Icc a b] a :=
  nhdsWithin_le_iff.mpr (mem_of_superset (Ioc_mem_nhdsGT hab) Ioc_subset_Icc_self)

private lemma rpow_neg_smul_rpow_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r μ : ℝ} (hr : 0 < r) (v : E) : r ^ (-μ) • (r ^ μ • v) = v := by
  rw [smul_smul, ← Real.rpow_add hr, neg_add_cancel, Real.rpow_zero, one_smul]

private lemma rpow_smul_rpow_neg_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r μ : ℝ} (hr : 0 < r) (v : E) : r ^ μ • (r ^ (-μ) • v) = v := by
  rw [smul_smul, ← Real.rpow_add hr, add_neg_cancel, Real.rpow_zero, one_smul]

/-! ### Interval-Integral Bridges for `riemannLiouvilleIntegral` -/

section RiemannLiouvilleBridges

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Interval-integral form of `riemannLiouvilleIntegral`: for $a \le x$,
$(I_{a^+}^\alpha f)(x) = \Gamma(\alpha)^{-1} \bullet \int_a^x (x - t)^{\alpha - 1} \bullet
f(t)\,\mathrm{d}t$. -/
theorem riemannLiouvilleIntegral_eq_inv_gamma_smul_intervalIntegral
    {α a x : ℝ} (f : ℝ → E) (hax : a ≤ x) :
    riemannLiouvilleIntegral α a f x =
      (Real.Gamma α)⁻¹ • ∫ t in a..x, (x - t) ^ (α - 1) • f t := by
  rw [riemannLiouvilleIntegral_def, intervalIntegral.integral_of_le hax,
    integral_Ioc_eq_integral_Ioo, ← integral_smul]
  exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by rw [div_eq_inv_mul, mul_smul]

/-- Real quotient-kernel form of `riemannLiouvilleIntegral`: for $a \le x$ and
$f : \mathbb{R} \to \mathbb{R}$,
$(I_{a^+}^\alpha f)(x) = \Gamma(\alpha)^{-1} \int_a^x \frac{f(t)}{(x - t)^{1 - \alpha}}\,
\mathrm{d}t$. -/
theorem riemannLiouvilleIntegral_eq_div_integral {α a x : ℝ} (f : ℝ → ℝ) (hax : a ≤ x) :
    riemannLiouvilleIntegral α a f x =
      (Real.Gamma α)⁻¹ * ∫ t in a..x, f t / (x - t) ^ (1 - α) := by
  rw [riemannLiouvilleIntegral_eq_inv_gamma_smul_intervalIntegral f hax, smul_eq_mul,
    intervalIntegral.integral_of_le hax, intervalIntegral.integral_of_le hax,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  congr 1
  exact setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ by
    rw [smul_eq_mul, show α - 1 = -(1 - α) by ring, Real.rpow_neg (sub_pos.mpr ht.2).le,
      div_eq_inv_mul]

end RiemannLiouvilleBridges

/-! ### Power-Weighted Continuous Spaces $C_\mu([a, b]; E)$ -/

section WeightedContinuous

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Membership in $C_\mu([a, b]; E)$: there exists $g : \mathbb{R} \to E$ continuous on $[a, b]$
such that $g(x) = (x - a)^\mu \bullet f(x)$ for all $x \in (a, b]$. -/
def MemWeightedContinuousOn (μ a b : ℝ) (f : ℝ → E) : Prop :=
  ∃ g : ℝ → E, ContinuousOn g (Icc a b) ∧ ∀ x ∈ Ioc a b, g x = (x - a) ^ μ • f x

@[simp, grind =]
theorem memWeightedContinuousOn_iff {μ a b : ℝ} {f : ℝ → E} :
    MemWeightedContinuousOn μ a b f ↔
      ∃ g : ℝ → E, ContinuousOn g (Icc a b) ∧ ∀ x ∈ Ioc a b, g x = (x - a) ^ μ • f x := Iff.rfl

/-- `MemWeightedContinuousOn` depends only on the values of $f$ on $(a, b]$. -/
theorem MemWeightedContinuousOn.congr {μ a b : ℝ} {f₁ f₂ : ℝ → E}
    (hf : MemWeightedContinuousOn μ a b f₁) (h : EqOn f₁ f₂ (Ioc a b)) :
    MemWeightedContinuousOn μ a b f₂ :=
  let ⟨g, hg, hfg⟩ := hf; ⟨g, hg, fun x hx ↦ by rw [hfg x hx, h hx]⟩

/-- The zero function belongs to $C_\mu([a, b]; E)$. -/
theorem MemWeightedContinuousOn.zero_fun (μ a b : ℝ) :
    MemWeightedContinuousOn μ a b (fun _ ↦ (0 : E)) :=
  ⟨fun _ ↦ 0, continuousOn_const, fun _ _ ↦ by simp⟩

/-- Every function continuous on $[a, b]$ belongs to $C_\mu([a, b]; E)$ for $\mu \ge 0$. -/
theorem MemWeightedContinuousOn.of_continuousOn {μ a b : ℝ} {f : ℝ → E}
    (hμ : 0 ≤ μ) (hf : ContinuousOn f (Icc a b)) : MemWeightedContinuousOn μ a b f :=
  ⟨fun x ↦ (x - a) ^ μ • f x,
    ((continuousOn_id.sub continuousOn_const).rpow_const fun _ _ ↦ Or.inr hμ).smul hf,
    fun _ _ ↦ rfl⟩

/-- Every constant function belongs to $C_\mu([a, b]; E)$ for $\mu \ge 0$. -/
theorem MemWeightedContinuousOn.const {μ a b : ℝ} (hμ : 0 ≤ μ) (c : E) :
    MemWeightedContinuousOn μ a b (fun _ ↦ c) :=
  MemWeightedContinuousOn.of_continuousOn hμ continuousOn_const

/-- $C_\mu([a, b]; E)$ is closed under pointwise addition. -/
theorem MemWeightedContinuousOn.add {μ a b : ℝ} {f₁ f₂ : ℝ → E}
    (hf₁ : MemWeightedContinuousOn μ a b f₁) (hf₂ : MemWeightedContinuousOn μ a b f₂) :
    MemWeightedContinuousOn μ a b (fun x ↦ f₁ x + f₂ x) :=
  let ⟨g₁, hg₁, h₁⟩ := hf₁; let ⟨g₂, hg₂, h₂⟩ := hf₂
  ⟨fun x ↦ g₁ x + g₂ x, hg₁.add hg₂, fun x hx ↦ by dsimp only; rw [h₁ x hx, h₂ x hx, smul_add]⟩

/-- $C_\mu([a, b]; E)$ is closed under pointwise subtraction. -/
theorem MemWeightedContinuousOn.sub {μ a b : ℝ} {f₁ f₂ : ℝ → E}
    (hf₁ : MemWeightedContinuousOn μ a b f₁) (hf₂ : MemWeightedContinuousOn μ a b f₂) :
    MemWeightedContinuousOn μ a b (fun x ↦ f₁ x - f₂ x) :=
  let ⟨g₁, hg₁, h₁⟩ := hf₁; let ⟨g₂, hg₂, h₂⟩ := hf₂
  ⟨fun x ↦ g₁ x - g₂ x, hg₁.sub hg₂, fun x hx ↦ by dsimp only; rw [h₁ x hx, h₂ x hx, smul_sub]⟩

/-- $C_\mu([a, b]; E)$ is closed under pointwise negation. -/
theorem MemWeightedContinuousOn.neg {μ a b : ℝ} {f : ℝ → E}
    (hf : MemWeightedContinuousOn μ a b f) : MemWeightedContinuousOn μ a b (fun x ↦ -f x) :=
  let ⟨g, hg, hfg⟩ := hf; ⟨fun x ↦ -g x, hg.neg, fun x hx ↦ by dsimp only; rw [hfg x hx, smul_neg]⟩

/-- $C_\mu([a, b]; E)$ is closed under real scalar multiplication. -/
theorem MemWeightedContinuousOn.smul {μ a b : ℝ} {f : ℝ → E}
    (hf : MemWeightedContinuousOn μ a b f) (c : ℝ) :
    MemWeightedContinuousOn μ a b (fun x ↦ c • f x) :=
  let ⟨g, hg, hfg⟩ := hf
  ⟨fun x ↦ c • g x, hg.const_smul c, fun x hx ↦ by dsimp only; rw [hfg x hx, smul_comm]⟩

/-- Every function in $C_\mu([a, b]; E)$ is continuous on $(a, b]$. -/
theorem MemWeightedContinuousOn.continuousOn_Ioc {μ a b : ℝ} {f : ℝ → E}
    (hf : MemWeightedContinuousOn μ a b f) : ContinuousOn f (Ioc a b) := by
  obtain ⟨g, hg, hfg⟩ := hf
  exact ((((continuousOn_id (s := Ioc a b)).sub continuousOn_const).rpow_const (p := -μ)
    fun x hx ↦ Or.inl (sub_pos.mpr hx.1).ne').smul (hg.mono Ioc_subset_Icc_self)).congr
    fun x hx ↦ by
      change f x = (x - a) ^ (-μ) • g x
      rw [hfg x hx, rpow_neg_smul_rpow_smul (sub_pos.mpr hx.1)]

/-- If $\mu_1 \le \mu_2$, then $C_{\mu_1}([a, b]; E) \subseteq C_{\mu_2}([a, b]; E)$. -/
theorem MemWeightedContinuousOn.mono_weight {μ₁ μ₂ a b : ℝ} {f : ℝ → E}
    (hf : MemWeightedContinuousOn μ₁ a b f) (hμ : μ₁ ≤ μ₂) :
    MemWeightedContinuousOn μ₂ a b f :=
  let ⟨g, hg, hfg⟩ := hf
  ⟨fun x ↦ (x - a) ^ (μ₂ - μ₁) • g x,
    ((continuousOn_id.sub continuousOn_const).rpow_const
      fun _ _ ↦ Or.inr (sub_nonneg.mpr hμ)).smul hg,
    fun x hx ↦ by
      dsimp only; rw [hfg x hx, smul_smul, ← Real.rpow_add (sub_pos.mpr hx.1), sub_add_cancel]⟩

/-- If $b' \le b$, then $C_\mu([a, b]; E) \subseteq C_\mu([a, b']; E)$. -/
theorem MemWeightedContinuousOn.mono_interval {μ a b b' : ℝ} {f : ℝ → E}
    (hf : MemWeightedContinuousOn μ a b f) (hb : b' ≤ b) :
    MemWeightedContinuousOn μ a b' f :=
  let ⟨g, hg, hfg⟩ := hf
  ⟨g, hg.mono (Icc_subset_Icc_right hb), fun x hx ↦ hfg x (Ioc_subset_Ioc_right hb hx)⟩

/-- Whenever $0 \le \mu + \delta - 1$, $x \mapsto (x - a)^{\delta - 1} \bullet c \in
C_\mu([a, b]; E)$. -/
theorem memWeightedContinuousOn_sub_rpow_smul {μ δ a b : ℝ} (h : 0 ≤ μ + δ - 1) (c : E) :
    MemWeightedContinuousOn μ a b (fun x ↦ (x - a) ^ (δ - 1) • c) :=
  ⟨fun x ↦ (x - a) ^ (μ + δ - 1) • c,
    ((continuousOn_id.sub continuousOn_const).rpow_const fun _ _ ↦ Or.inr h).smul
      continuousOn_const,
    fun x hx ↦ by
      dsimp only; rw [smul_smul, ← Real.rpow_add (sub_pos.mpr hx.1), add_sub_assoc]⟩

/-- For $a < b$, $f$ is continuous on $[a, b]$ iff $f \in C_0([a, b]; E)$ and
$\lim_{x \to a^+} f(x) = f(a)$. -/
theorem continuousOn_Icc_iff_memWeightedContinuousOn_zero {a b : ℝ} {f : ℝ → E} (hab : a < b) :
    ContinuousOn f (Icc a b) ↔
      MemWeightedContinuousOn 0 a b f ∧ Tendsto f (𝓝[>] a) (𝓝 (f a)) := by
  refine ⟨fun hf ↦ ⟨MemWeightedContinuousOn.of_continuousOn le_rfl hf,
    (hf a ⟨le_rfl, hab.le⟩).mono_left (nhdsGT_le_nhdsWithin_Icc hab)⟩, ?_⟩
  rintro ⟨⟨g, hg, hfg⟩, hlim⟩
  have hge : EqOn g f (Ioc a b) := fun x hx ↦ by simpa [Real.rpow_zero] using hfg x hx
  have hga : g a = f a := tendsto_nhds_unique
    ((hg a ⟨le_rfl, hab.le⟩).mono_left (nhdsGT_le_nhdsWithin_Icc hab))
    (hlim.congr' (eventuallyEq_of_mem (Ioc_mem_nhdsGT hab) hge.symm))
  exact hg.congr fun x hx ↦
    hx.1.eq_or_lt.elim (fun h ↦ h ▸ hga.symm) fun hax ↦ (hge ⟨hax, hx.2⟩).symm

/-- Every $f \in C_\mu([a, b]; E)$ with $\mu < 1$ is interval integrable on $[a, x]$ for
$x \in [a, b]$. -/
theorem MemWeightedContinuousOn.intervalIntegrable {μ a b x : ℝ} {f : ℝ → E}
    (hf : MemWeightedContinuousOn μ a b f) (hμ : μ < 1) (hx : x ∈ Icc a b) :
    IntervalIntegrable f volume a x := by
  rcases hx.1.eq_or_lt with rfl | hax
  · exact IntervalIntegrable.refl
  · have hmeas : AEStronglyMeasurable f (volume.restrict (Ioo a x)) :=
      (hf.continuousOn_Ioc.mono
        (Ioo_subset_Ioc_self.trans (Ioc_subset_Ioc_right hx.2))).aestronglyMeasurable
        measurableSet_Ioo
    obtain ⟨g, hg, hfg⟩ := hf
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
    have hpow : IntegrableOn (fun t : ℝ ↦ (t - a) ^ (-μ)) (Ioo a x) :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hax.le).mp (by
        simpa [sub_self] using (intervalIntegral.intervalIntegrable_rpow'
          (a := 0) (b := x - a) (by linarith : -1 < -μ)).comp_sub_right a)
    refine (intervalIntegrable_iff_integrableOn_Ioo_of_le hax.le).mpr
      ((hpow.const_mul M).mono' hmeas ?_)
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have hta : 0 < t - a := sub_pos.mpr ht.1
    have ht_Ioc : t ∈ Ioc a b := ⟨ht.1, ht.2.le.trans hx.2⟩
    rw [← rpow_neg_smul_rpow_smul hta (f t), ← hfg t ht_Ioc, norm_smul,
      Real.norm_of_nonneg (Real.rpow_nonneg hta.le _), mul_comm]
    exact mul_le_mul_of_nonneg_right (hM t (Ioc_subset_Icc_self ht_Ioc))
      (Real.rpow_nonneg hta.le _)

/-- Positive non-vacuity witness on any `[Nontrivial E]` normed space. -/
theorem exists_memWeightedContinuousOn [Nontrivial E] (μ a b : ℝ) :
    ∃ f : ℝ → E, f ≠ 0 ∧ MemWeightedContinuousOn μ a b f := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  refine ⟨fun x ↦ (x - a) ^ ((1 - μ) - 1) • v, fun h ↦ hv ?_,
    memWeightedContinuousOn_sub_rpow_smul (by linarith) v⟩
  simpa using congrFun h (a + 1)

/-- Negative non-tautology witness on any `[Nontrivial E]` normed space for $a < b$. -/
theorem exists_not_memWeightedContinuousOn [Nontrivial E] {μ a b : ℝ} (hab : a < b) :
    ∃ f : ℝ → E, ¬ MemWeightedContinuousOn μ a b f := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  refine ⟨fun x ↦ (x - a) ^ (-μ - 1) • v, fun ⟨g, hg, hfg⟩ ↦ ?_⟩
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let K : ℝ := max M 0 + 1
  let δ : ℝ := min (b - a) (‖v‖ / (2 * K))
  have hK : 0 < K := by positivity
  have hδ : 0 < δ := lt_min (sub_pos.mpr hab) (by positivity)
  have hx : a + δ ∈ Ioc a b := ⟨by linarith, by linarith [min_le_left (b - a) (‖v‖ / (2 * K))]⟩
  have hnorm_g : ‖g (a + δ)‖ = ‖v‖ / δ := by
    rw [hfg (a + δ) hx]; dsimp only; simp only [add_sub_cancel_left]
    rw [smul_smul, ← Real.rpow_add hδ, show μ + (-μ - 1) = -1 by ring, Real.rpow_neg_one,
      norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hδ.le), inv_mul_eq_div]
  have h2K : 2 * K ≤ ‖v‖ / δ := by
    rw [le_div_iff₀ hδ]
    have hm := mul_le_mul_of_nonneg_left (min_le_right (b - a) (‖v‖ / (2 * K)))
      (by positivity : (0 : ℝ) ≤ 2 * K)
    rw [mul_div_cancel₀ _ (by positivity)] at hm; linarith
  linarith [hnorm_g ▸ hM (a + δ) (Ioc_subset_Icc_self hx),
    lt_of_le_of_lt (le_max_left M 0) (lt_add_one (max M 0))]

end WeightedContinuous

/-! ### Weighted Supremum Norm and Completeness -/

section WeightedNorm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Weighted supremum norm $\|f\|_{C_\mu[a, b]} = \sup_{x \in (a, b]} \|(x - a)^\mu \bullet
f(x)\|$. -/
noncomputable def weightedContinuousNorm (μ a b : ℝ) (f : ℝ → E) : ℝ :=
  sSup ((fun x ↦ ‖(x - a) ^ μ • f x‖) '' Ioc a b)

lemma weightedContinuousNorm_def (μ a b : ℝ) (f : ℝ → E) :
    weightedContinuousNorm μ a b f = sSup ((fun x ↦ ‖(x - a) ^ μ • f x‖) '' Ioc a b) := rfl

private lemma MemWeightedContinuousOn.bddAbove_norm_image {μ a b : ℝ} {f : ℝ → E}
    (hf : MemWeightedContinuousOn μ a b f) :
    BddAbove ((fun x ↦ ‖(x - a) ^ μ • f x‖) '' Ioc a b) := by
  obtain ⟨g, hg, hfg⟩ := hf; obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  exact ⟨M, by
    rintro _ ⟨x, hx, rfl⟩; dsimp only; rw [← hfg x hx]; exact hM x (Ioc_subset_Icc_self hx)⟩

/-- `weightedContinuousNorm` is nonnegative. -/
theorem weightedContinuousNorm_nonneg (μ a b : ℝ) (f : ℝ → E) :
    0 ≤ weightedContinuousNorm μ a b f :=
  Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; exact norm_nonneg _)

/-- Whenever $b \le a$, `weightedContinuousNorm μ a b f = 0`. -/
theorem weightedContinuousNorm_of_le {μ a b : ℝ} (hba : b ≤ a) (f : ℝ → E) :
    weightedContinuousNorm μ a b f = 0 := by
  rw [weightedContinuousNorm_def, Ioc_eq_empty_of_le hba, image_empty, Real.sSup_empty]

/-- Pointwise weighted norm bound on $(a, b]$ for $f \in C_\mu([a, b]; E)$. -/
theorem norm_rpow_smul_le_weightedContinuousNorm {μ a b x : ℝ} {f : ℝ → E}
    (hf : MemWeightedContinuousOn μ a b f) (hx : x ∈ Ioc a b) :
    ‖(x - a) ^ μ • f x‖ ≤ weightedContinuousNorm μ a b f :=
  le_csSup hf.bddAbove_norm_image ⟨x, hx, rfl⟩

/-- Upper-bound characterization of `weightedContinuousNorm` for $f \in C_\mu([a, b]; E)$ and
$C \ge 0$. -/
theorem weightedContinuousNorm_le_iff {μ a b C : ℝ} {f : ℝ → E}
    (hf : MemWeightedContinuousOn μ a b f) (hC : 0 ≤ C) :
    weightedContinuousNorm μ a b f ≤ C ↔ ∀ x ∈ Ioc a b, ‖(x - a) ^ μ • f x‖ ≤ C :=
  ⟨fun h x hx ↦ (norm_rpow_smul_le_weightedContinuousNorm hf hx).trans h,
    fun h ↦ Real.sSup_le (by rintro _ ⟨x, hx, rfl⟩; exact h x hx) hC⟩

/-- `weightedContinuousNorm` depends only on the values of $f$ on $(a, b]$. -/
theorem weightedContinuousNorm_congr {μ a b : ℝ} {f₁ f₂ : ℝ → E} (h : EqOn f₁ f₂ (Ioc a b)) :
    weightedContinuousNorm μ a b f₁ = weightedContinuousNorm μ a b f₂ := by
  rw [weightedContinuousNorm_def, weightedContinuousNorm_def]
  congr 1; exact image_congr fun x hx ↦ by rw [h hx]

@[simp]
theorem weightedContinuousNorm_zero_fun (μ a b : ℝ) :
    weightedContinuousNorm μ a b (fun _ ↦ (0 : E)) = 0 :=
  le_antisymm ((weightedContinuousNorm_le_iff (MemWeightedContinuousOn.zero_fun μ a b) le_rfl).mpr
    fun _ _ ↦ by simp) (weightedContinuousNorm_nonneg μ a b _)

@[simp]
theorem weightedContinuousNorm_neg (μ a b : ℝ) (f : ℝ → E) :
    weightedContinuousNorm μ a b (-f) = weightedContinuousNorm μ a b f := by
  rw [weightedContinuousNorm_def, weightedContinuousNorm_def]
  congr 1; exact image_congr fun _ _ ↦ by simp [smul_neg]

/-- Positive homogeneity of `weightedContinuousNorm` under real scalar multiplication. -/
theorem weightedContinuousNorm_smul (μ a b c : ℝ) (f : ℝ → E) :
    weightedContinuousNorm μ a b (fun x ↦ c • f x) = |c| * weightedContinuousNorm μ a b f := by
  rw [weightedContinuousNorm_def, weightedContinuousNorm_def, ← smul_eq_mul,
    ← Real.sSup_smul_of_nonneg (abs_nonneg c)]
  congr 1; ext r
  exact ⟨fun ⟨x, hx, hr⟩ ↦ ⟨‖(x - a) ^ μ • f x‖, ⟨x, hx, rfl⟩, by
      rw [← hr]; simp only [smul_eq_mul, smul_comm ((x - a) ^ μ) c, norm_smul, Real.norm_eq_abs]⟩,
    fun ⟨_, ⟨x, hx, rfl⟩, hr⟩ ↦ ⟨x, hx, by
      rw [← hr]; simp only [smul_eq_mul, smul_comm ((x - a) ^ μ) c, norm_smul, Real.norm_eq_abs]⟩⟩

/-- Subadditivity of `weightedContinuousNorm` on $C_\mu([a, b]; E)$. -/
theorem weightedContinuousNorm_add_le {μ a b : ℝ} {f₁ f₂ : ℝ → E}
    (hf₁ : MemWeightedContinuousOn μ a b f₁) (hf₂ : MemWeightedContinuousOn μ a b f₂) :
    weightedContinuousNorm μ a b (fun x ↦ f₁ x + f₂ x) ≤
      weightedContinuousNorm μ a b f₁ + weightedContinuousNorm μ a b f₂ :=
  (weightedContinuousNorm_le_iff (hf₁.add hf₂)
    (add_nonneg (weightedContinuousNorm_nonneg _ _ _ _)
      (weightedContinuousNorm_nonneg _ _ _ _))).mpr fun x hx ↦ by
    rw [smul_add]
    exact (norm_add_le _ _).trans (add_le_add (norm_rpow_smul_le_weightedContinuousNorm hf₁ hx)
      (norm_rpow_smul_le_weightedContinuousNorm hf₂ hx))

/-- Symmetry of the weighted distance: $\|f_1 - f_2\|_{C_\mu[a, b]} = \|f_2 - f_1\|_{C_\mu[a, b]}$.
-/
theorem weightedContinuousNorm_sub_comm (μ a b : ℝ) (f₁ f₂ : ℝ → E) :
    weightedContinuousNorm μ a b (fun x ↦ f₁ x - f₂ x) =
      weightedContinuousNorm μ a b (fun x ↦ f₂ x - f₁ x) := by
  rw [show (fun x ↦ f₂ x - f₁ x) = -(fun x ↦ f₁ x - f₂ x) by ext x; simp,
    weightedContinuousNorm_neg]

/-- Triangle inequality for the weighted distance on $C_\mu([a, b]; E)$. -/
theorem weightedContinuousNorm_sub_triangle {μ a b : ℝ} {f₁ f₂ f₃ : ℝ → E}
    (hf₁ : MemWeightedContinuousOn μ a b f₁) (hf₂ : MemWeightedContinuousOn μ a b f₂)
    (hf₃ : MemWeightedContinuousOn μ a b f₃) :
    weightedContinuousNorm μ a b (fun x ↦ f₁ x - f₃ x) ≤
      weightedContinuousNorm μ a b (fun x ↦ f₁ x - f₂ x) +
        weightedContinuousNorm μ a b (fun x ↦ f₂ x - f₃ x) := by
  rw [show (fun x ↦ f₁ x - f₃ x) = fun x ↦ (f₁ x - f₂ x) + (f₂ x - f₃ x) by ext x; abel]
  exact weightedContinuousNorm_add_le (hf₁.sub hf₂) (hf₂.sub hf₃)

/-- If $\|f_1 - f_2\|_{C_\mu[a, b]} = 0$ for $f_1, f_2 \in C_\mu([a, b]; E)$, then $f_1 = f_2$ on
$(a, b]$. -/
theorem eqOn_of_weightedContinuousNorm_sub_eq_zero {μ a b : ℝ} {f₁ f₂ : ℝ → E}
    (hf₁ : MemWeightedContinuousOn μ a b f₁) (hf₂ : MemWeightedContinuousOn μ a b f₂)
    (h0 : weightedContinuousNorm μ a b (fun x ↦ f₁ x - f₂ x) = 0) :
    EqOn f₁ f₂ (Ioc a b) := fun _ hx ↦
  sub_eq_zero.mp ((smul_eq_zero.mp (norm_le_zero_iff.mp
    ((norm_rpow_smul_le_weightedContinuousNorm (hf₁.sub hf₂) hx).trans_eq h0))).resolve_left
    (Real.rpow_pos_of_pos (sub_pos.mpr hx.1) _).ne')

/-- Identity of indiscernibles on $(a, b]$: $\|f_1 - f_2\|_{C_\mu[a, b]} = 0 \iff f_1 = f_2$ on
$(a, b]$. -/
theorem weightedContinuousNorm_sub_eq_zero_iff_eqOn {μ a b : ℝ} {f₁ f₂ : ℝ → E}
    (hf₁ : MemWeightedContinuousOn μ a b f₁) (hf₂ : MemWeightedContinuousOn μ a b f₂) :
    weightedContinuousNorm μ a b (fun x ↦ f₁ x - f₂ x) = 0 ↔ EqOn f₁ f₂ (Ioc a b) :=
  ⟨eqOn_of_weightedContinuousNorm_sub_eq_zero hf₁ hf₂, fun h ↦ by
    rw [weightedContinuousNorm_congr (f₂ := fun _ ↦ (0 : E)) fun x hx ↦ sub_eq_zero.mpr (h hx),
      weightedContinuousNorm_zero_fun]⟩

/-- For $a < b$, $\|f\|_{C_\mu[a, b]} = \sup_{x \in [a, b]} \|g(x)\|$ for any continuous extension
$g$ of $x \mapsto (x - a)^\mu \bullet f(x)$ on $[a, b]$. -/
theorem weightedContinuousNorm_eq_sSup_Icc {μ a b : ℝ} {f g : ℝ → E}
    (hab : a < b) (hg : ContinuousOn g (Icc a b))
    (hfg : ∀ x ∈ Ioc a b, g x = (x - a) ^ μ • f x) :
    weightedContinuousNorm μ a b f = sSup ((fun x ↦ ‖g x‖) '' Icc a b) := by
  have hf : MemWeightedContinuousOn μ a b f := ⟨g, hg, hfg⟩
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  apply le_antisymm
  · rw [weightedContinuousNorm_def]
    refine csSup_le_csSup ⟨M, by rintro _ ⟨x, hx, rfl⟩; exact hM x hx⟩
      ⟨‖(b - a) ^ μ • f b‖, b, ⟨hab, le_rfl⟩, rfl⟩ ?_
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨x, Ioc_subset_Icc_self hx, by dsimp only; rw [hfg x hx]⟩
  · refine csSup_le ⟨‖g a‖, a, ⟨le_rfl, hab.le⟩, rfl⟩ ?_
    rintro _ ⟨x, hx, rfl⟩; dsimp only
    rcases hx.1.eq_or_lt with rfl | hax
    · refine le_of_tendsto (((hg a ⟨le_rfl, hab.le⟩).norm).mono_left
        (nhdsGT_le_nhdsWithin_Icc hab)) ?_
      filter_upwards [Ioc_mem_nhdsGT hab] with t ht
      rw [hfg t ht]; exact norm_rpow_smul_le_weightedContinuousNorm hf ht
    · rw [hfg x ⟨hax, hx.2⟩]; exact norm_rpow_smul_le_weightedContinuousNorm hf ⟨hax, hx.2⟩

/-- **Completeness of $C_\mu([a, b]; E)$**: on a real Banach space $E$, every sequence in
$C_\mu([a, b]; E)$ Cauchy in `weightedContinuousNorm μ a b` converges to a limit in
$C_\mu([a, b]; E)$. -/
theorem exists_memWeightedContinuousOn_tendsto_of_cauchy [CompleteSpace E]
    {μ a b : ℝ} {f : ℕ → ℝ → E}
    (hf : ∀ n, MemWeightedContinuousOn μ a b (f n))
    (hcauchy : ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N,
      weightedContinuousNorm μ a b (fun x ↦ f m x - f n x) < ε) :
    ∃ f_lim : ℝ → E, MemWeightedContinuousOn μ a b f_lim ∧
      Tendsto (fun n ↦ weightedContinuousNorm μ a b (fun x ↦ f n x - f_lim x)) atTop (𝓝 0) := by
  rcases le_or_gt b a with hba | hab
  · exact ⟨fun _ ↦ 0, MemWeightedContinuousOn.zero_fun μ a b, by
      simp [weightedContinuousNorm_of_le hba]⟩
  · choose g hg hfg using fun n ↦ hf n
    have hg_diff : ∀ m n, ∀ x ∈ Icc a b,
        ‖g m x - g n x‖ ≤ weightedContinuousNorm μ a b (fun t ↦ f m t - f n t) := by
      intro m n x hx
      have hsub : ContinuousOn (fun t ↦ g m t - g n t) (Icc a b) := (hg m).sub (hg n)
      rw [weightedContinuousNorm_eq_sSup_Icc hab hsub
        (fun t ht ↦ by rw [hfg m t ht, hfg n t ht, smul_sub])]
      obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hsub
      exact le_csSup ⟨M, by rintro _ ⟨t, ht, rfl⟩; exact hM t ht⟩ ⟨x, hx, rfl⟩
    have hpt : ∀ x ∈ Icc a b, ∃ y : E, Tendsto (fun n ↦ g n x) atTop (𝓝 y) := fun x hx ↦
      cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr fun ε hε ↦
        let ⟨N, hN⟩ := hcauchy ε hε
        ⟨N, fun m hm n hn ↦ by
          rw [dist_eq_norm]; exact (hg_diff m n x hx).trans_lt (hN m hm n hn)⟩)
    classical
    let g_lim : ℝ → E := fun x ↦ if hx : x ∈ Icc a b then (hpt x hx).choose else 0
    have hgl : ∀ x ∈ Icc a b, Tendsto (fun n ↦ g n x) atTop (𝓝 (g_lim x)) := fun x hx ↦ by
      simp only [g_lim, hx, ↓reduceDIte]; exact (hpt x hx).choose_spec
    have htail : ∀ {ε : ℝ}, 0 < ε → ∃ N, ∀ m ≥ N, ∀ x ∈ Icc a b, ‖g m x - g_lim x‖ ≤ ε :=
      fun {ε} hε ↦ let ⟨N, hN⟩ := hcauchy ε hε
      ⟨N, fun m hm x hx ↦ le_of_tendsto ((tendsto_const_nhds.sub (hgl x hx)).norm)
        (by filter_upwards [eventually_ge_atTop N] with n hn
            exact (hg_diff m n x hx).trans (hN m hm n hn).le)⟩
    have hunif : TendstoUniformlyOn g g_lim atTop (Icc a b) :=
      Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ by
        obtain ⟨N, hN⟩ := htail (half_pos hε)
        filter_upwards [eventually_ge_atTop N] with m hm x hx
        rw [dist_comm, dist_eq_norm]; linarith [hN m hm x hx]
    let f_lim : ℝ → E := fun x ↦ (x - a) ^ (-μ) • g_lim x
    have hf_lim : MemWeightedContinuousOn μ a b f_lim :=
      ⟨g_lim, hunif.continuousOn (Eventually.of_forall hg).frequently, fun x hx ↦ by
        dsimp only [f_lim]; exact (rpow_smul_rpow_neg_smul (sub_pos.mpr hx.1) _).symm⟩
    refine ⟨f_lim, hf_lim, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
    obtain ⟨N, hN⟩ := htail (half_pos hε)
    refine ⟨N, fun m hm ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (weightedContinuousNorm_nonneg μ a b _)]
    have hle : weightedContinuousNorm μ a b (fun x ↦ f m x - f_lim x) ≤ ε / 2 :=
      (weightedContinuousNorm_le_iff ((hf m).sub hf_lim) (half_pos hε).le).mpr fun x hx ↦ by
        rw [smul_sub, ← hfg m x hx]; dsimp only [f_lim]
        rw [rpow_smul_rpow_neg_smul (sub_pos.mpr hx.1)]
        exact hN m hm x (Ioc_subset_Icc_self hx)
    linarith

end WeightedNorm

/-! ### Power-Weighted $C^n$ Spaces $C_\mu^n([a, b]; E)$ -/

section WeightedContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Membership in $C_\mu^n([a, b]; E)$: $C_\mu([a, b]; E)$ for $n = 0$, and $f \in C^n([a, b]; E)$
with $f^{(n)}$ differentiable on $(a, b)$ and $f^{(n + 1)} \in C_\mu([a, b]; E)$ for $n + 1$. -/
def MemWeightedContDiffOn : ℕ → ℝ → ℝ → ℝ → (ℝ → E) → Prop
  | 0, μ, a, b, f => MemWeightedContinuousOn μ a b f
  | n + 1, μ, a, b, f =>
      ContDiffOn ℝ n f (Icc a b) ∧
        (∀ x ∈ Ioo a b, DifferentiableAt ℝ (iteratedDeriv n f) x) ∧
        MemWeightedContinuousOn μ a b (iteratedDeriv (n + 1) f)

/-- Weighted $C^n$ norm $\|f\|_{C_\mu^n[a, b]} = \sum_{k < n} \|f^{(k)}\|_{C_0[a, b]} +
\|f^{(n)}\|_{C_\mu[a, b]}$. -/
noncomputable def weightedContDiffNorm (n : ℕ) (μ a b : ℝ) (f : ℝ → E) : ℝ :=
  (∑ k ∈ Finset.range n, weightedContinuousNorm 0 a b (iteratedDeriv k f)) +
    weightedContinuousNorm μ a b (iteratedDeriv n f)

@[simp, grind =]
theorem memWeightedContDiffOn_zero_iff {μ a b : ℝ} {f : ℝ → E} :
    MemWeightedContDiffOn 0 μ a b f ↔ MemWeightedContinuousOn μ a b f := Iff.rfl

@[simp, grind =]
theorem memWeightedContDiffOn_succ_iff {n : ℕ} {μ a b : ℝ} {f : ℝ → E} :
    MemWeightedContDiffOn (n + 1) μ a b f ↔
      ContDiffOn ℝ n f (Icc a b) ∧
        (∀ x ∈ Ioo a b, DifferentiableAt ℝ (iteratedDeriv n f) x) ∧
        MemWeightedContinuousOn μ a b (iteratedDeriv (n + 1) f) := Iff.rfl

/-- Characterization of $C_\mu^1([a, b]; E)$: $f$ is continuous on $[a, b]$, differentiable on
$(a, b)$, and $f' \in C_\mu([a, b]; E)$. -/
theorem memWeightedContDiffOn_one_iff {μ a b : ℝ} {f : ℝ → E} :
    MemWeightedContDiffOn 1 μ a b f ↔
      ContinuousOn f (Icc a b) ∧
        (∀ x ∈ Ioo a b, DifferentiableAt ℝ f x) ∧
        MemWeightedContinuousOn μ a b (deriv f) := by
  rw [memWeightedContDiffOn_succ_iff]
  simp [contDiffOn_zero, iteratedDeriv_zero, iteratedDeriv_one]

lemma weightedContDiffNorm_def (n : ℕ) (μ a b : ℝ) (f : ℝ → E) :
    weightedContDiffNorm n μ a b f =
      (∑ k ∈ Finset.range n, weightedContinuousNorm 0 a b (iteratedDeriv k f)) +
        weightedContinuousNorm μ a b (iteratedDeriv n f) := rfl

@[simp, grind =]
theorem weightedContDiffNorm_zero (μ a b : ℝ) (f : ℝ → E) :
    weightedContDiffNorm 0 μ a b f = weightedContinuousNorm μ a b f := by
  simp [weightedContDiffNorm_def]

/-- At order $n = 1$, `weightedContDiffNorm` equals $\|f\|_{C_0[a, b]} + \|f'\|_{C_\mu[a, b]}$. -/
theorem weightedContDiffNorm_one (μ a b : ℝ) (f : ℝ → E) :
    weightedContDiffNorm 1 μ a b f =
      weightedContinuousNorm 0 a b f + weightedContinuousNorm μ a b (deriv f) := by
  simp [weightedContDiffNorm_def, iteratedDeriv_one]

/-- `weightedContDiffNorm` is nonnegative. -/
theorem weightedContDiffNorm_nonneg (n : ℕ) (μ a b : ℝ) (f : ℝ → E) :
    0 ≤ weightedContDiffNorm n μ a b f :=
  add_nonneg (Finset.sum_nonneg fun _ _ ↦ weightedContinuousNorm_nonneg _ _ _ _)
    (weightedContinuousNorm_nonneg _ _ _ _)

/-- Positive non-vacuity witness for `MemWeightedContDiffOn` on any `[Nontrivial E]` space. -/
theorem exists_memWeightedContDiffOn [Nontrivial E] (n : ℕ) (μ a b : ℝ) :
    ∃ f : ℝ → E, f ≠ 0 ∧ MemWeightedContDiffOn n μ a b f := by
  cases n with
  | zero => exact exists_memWeightedContinuousOn μ a b
  | succ m =>
    obtain ⟨v, hv⟩ := exists_ne (0 : E)
    refine ⟨fun _ ↦ v, fun h ↦ hv (congrFun h 0), contDiffOn_const, fun _ _ ↦ ?_, ?_⟩
    · rw [show iteratedDeriv m (fun _ : ℝ ↦ v) = fun _ ↦ if m = 0 then v else 0 from
        funext fun _ ↦ iteratedDeriv_const]
      exact differentiableAt_const _
    · have h0 : iteratedDeriv (m + 1) (fun _ : ℝ ↦ v) = fun _ ↦ (0 : E) :=
        funext fun _ ↦ by simp [iteratedDeriv_const]
      rw [h0]
      exact MemWeightedContinuousOn.zero_fun μ a b

/-- Negative non-tautology witness for `MemWeightedContDiffOn` on any `[Nontrivial E]` space. -/
theorem exists_not_memWeightedContDiffOn [Nontrivial E] (n : ℕ) {μ a b : ℝ} (hab : a < b) :
    ∃ f : ℝ → E, ¬ MemWeightedContDiffOn n μ a b f := by
  cases n with
  | zero => exact exists_not_memWeightedContinuousOn hab
  | succ m =>
    obtain ⟨v, hv⟩ := exists_ne (0 : E)
    refine ⟨Set.indicator {a} (fun _ ↦ v), fun h ↦ ?_⟩
    have hlim1 : Tendsto (Set.indicator {a} (fun _ ↦ v)) (𝓝[>] a) (𝓝 v) := by
      simpa [Set.indicator_of_mem (mem_singleton a)] using
        (h.1.continuousOn a ⟨le_rfl, hab.le⟩).mono_left (nhdsGT_le_nhdsWithin_Icc hab)
    have hlim2 : Tendsto (Set.indicator {a} (fun _ ↦ v)) (𝓝[>] a) (𝓝 0) :=
      tendsto_const_nhds.congr' (eventuallyEq_of_mem (Ioc_mem_nhdsGT hab) fun t ht ↦
        (Set.indicator_of_notMem (by simp [ht.1.ne']) _).symm)
    exact hv (tendsto_nhds_unique hlim1 hlim2)

end WeightedContDiff

/-! ### Riemann–Liouville Fractional Integral on $C_\mu([a, b]; E)$ -/

section WeightedRiemannLiouville

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Beta-kernel interval integrability: for $p > 0$, $q > 0$, and $a \le x$,
$t \mapsto (t - a)^{p - 1} (x - t)^{q - 1}$ is interval integrable on $[a, x]$. -/
theorem intervalIntegrable_sub_rpow_mul_sub_rpow {p q a x : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hax : a ≤ x) :
    IntervalIntegrable (fun t ↦ (t - a) ^ (p - 1) * (x - t) ^ (q - 1)) volume a x := by
  rcases hax.eq_or_lt with rfl | hlt
  · exact IntervalIntegrable.refl
  · let m : ℝ := (a + x) / 2
    have ham : a < m := by dsimp [m]; linarith
    have hmx : m < x := by dsimp [m]; linarith
    have hp_int : IntervalIntegrable (fun t : ℝ ↦ (t - a) ^ (p - 1)) volume a m := by
      simpa [sub_self] using (intervalIntegral.intervalIntegrable_rpow'
        (a := 0) (b := m - a) (by linarith : -1 < p - 1)).comp_sub_right a
    have hq_int : IntervalIntegrable (fun t : ℝ ↦ (x - t) ^ (q - 1)) volume m x := by
      simpa [sub_self] using (intervalIntegral.intervalIntegrable_rpow'
        (a := 0) (b := x - m) (by linarith : -1 < q - 1)).comp_sub_left x |>.symm
    exact (hp_int.mul_continuousOn (by
      rw [uIcc_of_le ham.le]
      exact ((continuousOn_const (s := Icc a m)).sub continuousOn_id).rpow_const
        fun t ht ↦ Or.inl (sub_pos.mpr (ht.2.trans_lt hmx)).ne')).trans
      (hq_int.continuousOn_mul (by
        rw [uIcc_of_le hmx.le]
        exact ((continuousOn_id (s := Icc m x)).sub continuousOn_const).rpow_const
          fun t ht ↦ Or.inl (sub_pos.mpr (ham.trans_le ht.1)).ne'))

private lemma norm_rpow_smul_le_beta_kernel {α μ a b x t : ℝ} {f : ℝ → E}
    (hf : MemWeightedContinuousOn μ a b f) (hx : x ≤ b) (ht : t ∈ Ioo a x) :
    ‖(x - t) ^ (α - 1) • f t‖ ≤
      weightedContinuousNorm μ a b f * ((t - a) ^ ((1 - μ) - 1) * (x - t) ^ (α - 1)) := by
  have hta : 0 < t - a := sub_pos.mpr ht.1
  have hxt : 0 < x - t := sub_pos.mpr ht.2
  calc ‖(x - t) ^ (α - 1) • f t‖
      = (x - t) ^ (α - 1) * ((t - a) ^ (-μ) * ‖(t - a) ^ μ • f t‖) := by
        conv_lhs => rw [← rpow_neg_smul_rpow_smul (μ := μ) hta (f t)]
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hxt.le _),
          Real.norm_of_nonneg (Real.rpow_nonneg hta.le _)]
    _ ≤ (x - t) ^ (α - 1) * ((t - a) ^ (-μ) * weightedContinuousNorm μ a b f) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (norm_rpow_smul_le_weightedContinuousNorm hf ⟨ht.1, ht.2.le.trans hx⟩)
          (Real.rpow_nonneg hta.le _)) (Real.rpow_nonneg hxt.le _)
    _ = weightedContinuousNorm μ a b f * ((t - a) ^ ((1 - μ) - 1) * (x - t) ^ (α - 1)) := by
        rw [show (1 : ℝ) - μ - 1 = -μ by ring]; ring

/-- For $\alpha > 0$, $\mu < 1$, $f \in C_\mu([a, b]; E)$, and $x \in [a, b]$,
$t \mapsto (x - t)^{\alpha - 1} \bullet f(t)$ is interval integrable on $[a, x]$. -/
theorem intervalIntegrable_rpow_smul_of_memWeightedContinuousOn
    {α μ a b x : ℝ} {f : ℝ → E}
    (hα : 0 < α) (hμ : μ < 1) (hf : MemWeightedContinuousOn μ a b f) (hx : x ∈ Icc a b) :
    IntervalIntegrable (fun t ↦ (x - t) ^ (α - 1) • f t) volume a x := by
  rcases hx.1.eq_or_lt with rfl | hax
  · exact IntervalIntegrable.refl
  · have hdom : IntegrableOn (fun t : ℝ ↦ weightedContinuousNorm μ a b f *
        ((t - a) ^ ((1 - μ) - 1) * (x - t) ^ (α - 1))) (Ioo a x) :=
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le hax.le).mp
        (intervalIntegrable_sub_rpow_mul_sub_rpow (by linarith) hα hax.le)).const_mul _
    have hmeas : AEStronglyMeasurable (fun t ↦ (x - t) ^ (α - 1) • f t)
        (volume.restrict (Ioo a x)) :=
      (((continuousOn_const (s := Ioo a x)).sub continuousOn_id).rpow_const
        fun t ht ↦ Or.inl (sub_pos.mpr ht.2).ne').smul
        (hf.continuousOn_Ioc.mono (Ioo_subset_Ioc_self.trans (Ioc_subset_Ioc_right hx.2)))
        |>.aestronglyMeasurable measurableSet_Ioo
    refine (intervalIntegrable_iff_integrableOn_Ioo_of_le hax.le).mpr (hdom.mono' hmeas ?_)
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact norm_rpow_smul_le_beta_kernel hf hx.2 ht

/-- For $\alpha > 0$, $\mu < 1$, $f \in C_\mu([a, b]; E)$, and $x \in [a, b]$, $f$ satisfies
`RiemannLiouvilleIntegrable α a f x`. -/
theorem riemannLiouvilleIntegrable_of_memWeightedContinuousOn
    {α μ a b x : ℝ} {f : ℝ → E}
    (hα : 0 < α) (hμ : μ < 1) (hf : MemWeightedContinuousOn μ a b f) (hx : x ∈ Icc a b) :
    RiemannLiouvilleIntegrable α a f x := by
  rw [riemannLiouvilleIntegrable_iff]
  have hint : IntegrableOn (fun t ↦ (x - t) ^ (α - 1) • f t) (Ioo a x) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hx.1).mp
      (intervalIntegrable_rpow_smul_of_memWeightedContinuousOn hα hμ hf hx)
  exact IntegrableOn.congr_fun (hint.smul (Real.Gamma α)⁻¹)
    (fun _ _ ↦ by rw [Pi.smul_apply, div_eq_inv_mul, mul_smul]) measurableSet_Ioo

private lemma norm_riemannLiouvilleIntegral_le_of_memWeightedContinuousOn
    {α μ a b x : ℝ} {f : ℝ → E}
    (hα : 0 < α) (hμ : μ < 1) (hf : MemWeightedContinuousOn μ a b f) (hx : x ∈ Ioc a b) :
    ‖riemannLiouvilleIntegral α a f x‖ ≤
      Real.Gamma (1 - μ) / Real.Gamma (1 - μ + α) * (x - a) ^ (α - μ) *
        weightedContinuousNorm μ a b f := by
  have hG : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα
  let M : ℝ := weightedContinuousNorm μ a b f
  have hbeta : IntegrableOn
      (fun t : ℝ ↦ (M / Real.Gamma α) * ((t - a) ^ ((1 - μ) - 1) * (x - t) ^ (α - 1))) (Ioo a x) :=
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hx.1.le).mp
      (intervalIntegrable_sub_rpow_mul_sub_rpow (by linarith) hα hx.1.le)).const_mul _
  rw [riemannLiouvilleIntegral_def]
  calc ‖∫ t in Ioo a x, ((x - t) ^ (α - 1) / Real.Gamma α) • f t‖
      ≤ ∫ t in Ioo a x, (M / Real.Gamma α) * ((t - a) ^ ((1 - μ) - 1) * (x - t) ^ (α - 1)) := by
        refine norm_integral_le_of_norm_le hbeta ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        rw [div_eq_inv_mul, mul_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hG.le)]
        exact (mul_le_mul_of_nonneg_left (norm_rpow_smul_le_beta_kernel hf hx.2 ht)
          (inv_nonneg.mpr hG.le)).trans_eq (by dsimp only [M]; ring)
    _ = M * riemannLiouvilleIntegral α a (fun t ↦ (t - a) ^ (-μ)) x := by
        rw [riemannLiouvilleIntegral_def, ← integral_const_mul]
        exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by
          rw [smul_eq_mul, show (1 : ℝ) - μ - 1 = -μ by ring]; ring
    _ = Real.Gamma (1 - μ) / Real.Gamma (1 - μ + α) * (x - a) ^ (α - μ) * M := by
        rw [riemannLiouvilleIntegral_sub_rpow hα (by linarith) hx.1,
          show -μ + 1 = 1 - μ by ring, show α + -μ + 1 = 1 - μ + α by ring,
          show α + -μ = α - μ by ring]; ring

/-- Pointwise weighted norm estimate for $I_{a^+}^\alpha$ on $C_\mu([a, b]; E)$: for $\alpha > 0$,
$\mu < 1$, $f \in C_\mu([a, b]; E)$, and $x \in (a, b]$,
$\|(x - a)^\mu \bullet (I_{a^+}^\alpha f)(x)\| \le
\frac{\Gamma(1 - \mu)}{\Gamma(1 - \mu + \alpha)} (x - a)^\alpha \|f\|_{C_\mu[a, b]}$. -/
theorem norm_rpow_smul_riemannLiouvilleIntegral_le
    {α μ a b x : ℝ} {f : ℝ → E}
    (hα : 0 < α) (hμ : μ < 1) (hf : MemWeightedContinuousOn μ a b f) (hx : x ∈ Ioc a b) :
    ‖(x - a) ^ μ • riemannLiouvilleIntegral α a f x‖ ≤
      Real.Gamma (1 - μ) / Real.Gamma (1 - μ + α) * (x - a) ^ α *
        weightedContinuousNorm μ a b f := by
  have hxa : 0 < x - a := sub_pos.mpr hx.1
  rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hxa.le _)]
  refine (mul_le_mul_of_nonneg_left
    (norm_riemannLiouvilleIntegral_le_of_memWeightedContinuousOn hα hμ hf hx)
    (Real.rpow_nonneg hxa.le _)).trans_eq ?_
  calc (x - a) ^ μ * (Real.Gamma (1 - μ) / Real.Gamma (1 - μ + α) * (x - a) ^ (α - μ) *
          weightedContinuousNorm μ a b f)
      = Real.Gamma (1 - μ) / Real.Gamma (1 - μ + α) * ((x - a) ^ μ * (x - a) ^ (α - μ)) *
          weightedContinuousNorm μ a b f := by ring
    _ = _ := by rw [← Real.rpow_add hxa, add_sub_cancel]

omit [NormedSpace ℝ E] in
private lemma exists_clamped_continuous_extension {a b : ℝ} {g : ℝ → E}
    (hab : a ≤ b) (hg : ContinuousOn g (Icc a b)) :
    ∃ gext : ℝ → E, Continuous gext ∧ EqOn gext g (Icc a b) ∧ ∃ M ≥ 0, ∀ t, ‖gext t‖ ≤ M := by
  let clamp : ℝ → ℝ := fun t ↦ max a (min b t)
  have hmem : ∀ t, clamp t ∈ Icc a b := fun t ↦ ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  exact ⟨fun t ↦ g (clamp t),
    hg.comp_continuous (continuous_const.max (continuous_const.min continuous_id)) hmem,
    fun t ht ↦ by simp [clamp, min_eq_right ht.2, max_eq_right ht.1], M,
    (norm_nonneg (g a)).trans (hM a ⟨le_rfl, hab⟩), fun t ↦ hM (clamp t) (hmem t)⟩

private lemma exists_continuous_profile_riemannLiouvilleIntegral
    {α μ a b : ℝ} {f : ℝ → E} (hα : 0 < α) (hμ : μ < 1) (hab : a ≤ b)
    (hf : MemWeightedContinuousOn μ a b f) :
    ∃ H : ℝ → E, Continuous H ∧
      ∀ x ∈ Ioc a b, riemannLiouvilleIntegral α a f x =
        ((x - a) ^ (α - μ) / Real.Gamma α) • H x := by
  obtain ⟨g, hg, hfg⟩ := hf
  obtain ⟨gext, hgext_cont, hgext_eq, M, _, hgext_le⟩ :=
    exists_clamped_continuous_extension hab hg
  let H : ℝ → E := fun x ↦
    ∫ u in Ioo (0 : ℝ) 1, ((1 - u) ^ (α - 1) * u ^ (-μ)) • gext (a + (x - a) * u)
  have hdom : IntegrableOn (fun u : ℝ ↦ M * ((1 - u) ^ (α - 1) * u ^ (-μ))) (Ioo (0 : ℝ) 1) :=
    IntegrableOn.congr_fun
      (((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
        (intervalIntegrable_sub_rpow_mul_sub_rpow (p := 1 - μ) (by linarith) hα
          zero_le_one)).const_mul M)
      (fun _ _ ↦ by rw [sub_zero, show (1 : ℝ) - μ - 1 = -μ by ring]; ring) measurableSet_Ioo
  have hH_cont : Continuous H := by
    refine continuous_of_dominated (bound := fun u : ℝ ↦ M * ((1 - u) ^ (α - 1) * u ^ (-μ)))
      (fun x ↦ (((((continuousOn_const (s := Ioo 0 1)).sub continuousOn_id).rpow_const
          fun u hu ↦ Or.inl (sub_pos.mpr hu.2).ne').mul
        ((continuousOn_id (s := Ioo 0 1)).rpow_const fun u hu ↦ Or.inl hu.1.ne')).smul
        (hgext_cont.comp (continuous_const.add
          (continuous_const.mul continuous_id))).continuousOn).aestronglyMeasurable
        measurableSet_Ioo) ?_ hdom ?_
    · intro x
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      have hu0 : 0 < u := hu.1; have hu1 : 0 < 1 - u := sub_pos.mpr hu.2
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      exact (mul_le_mul_of_nonneg_left (hgext_le _) (by positivity)).trans_eq (by ring)
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with _ _
      exact continuous_const.smul (hgext_cont.comp
        (continuous_const.add ((continuous_id.sub continuous_const).mul continuous_const)))
  refine ⟨H, hH_cont, fun x hx ↦ ?_⟩
  have hL : 0 < x - a := sub_pos.mpr hx.1
  rw [riemannLiouvilleIntegral_eq_inv_gamma_smul_intervalIntegral f hx.1.le]
  have hshift : ∫ t in a..x, (x - t) ^ (α - 1) • f t =
      ∫ s in (0 : ℝ)..(x - a), ((x - a) - s) ^ (α - 1) • f (a + s) := by
    have hc := intervalIntegral.integral_comp_add_left
      (fun t ↦ (x - t) ^ (α - 1) • f t) a (a := (0 : ℝ)) (b := x - a)
    simp only [add_zero, add_sub_cancel] at hc; rw [← hc]
    exact intervalIntegral.integral_congr fun s _ ↦ by rw [show x - (a + s) = x - a - s by ring]
  have hscale : ∫ s in (0 : ℝ)..(x - a), ((x - a) - s) ^ (α - 1) • f (a + s) =
      (x - a) • ∫ u in (0 : ℝ)..1, ((x - a) - (x - a) * u) ^ (α - 1) • f (a + (x - a) * u) := by
    have hm := intervalIntegral.integral_comp_mul_left
      (fun s ↦ ((x - a) - s) ^ (α - 1) • f (a + s)) (a := (0 : ℝ)) (b := 1) hL.ne'
    simp only [mul_zero, mul_one] at hm
    rw [hm, smul_smul, mul_inv_cancel₀ hL.ne', one_smul]
  rw [hshift, hscale, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  have hcongr : ∫ u in Ioo (0 : ℝ) 1, ((x - a) - (x - a) * u) ^ (α - 1) • f (a + (x - a) * u) =
      (x - a) ^ (α - 1 - μ) • H x := by
    dsimp only [H]; rw [← integral_smul]
    refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
    have hu0 : 0 < u := hu.1; have hu1 : 0 < 1 - u := sub_pos.mpr hu.2
    have hmem : a + (x - a) * u ∈ Ioc a b := ⟨by nlinarith, by nlinarith [hx.2]⟩
    have hft : f (a + (x - a) * u) = ((x - a) * u) ^ (-μ) • gext (a + (x - a) * u) := by
      rw [hgext_eq (Ioc_subset_Icc_self hmem), hfg _ hmem, add_sub_cancel_left,
        rpow_neg_smul_rpow_smul (mul_pos hL hu0)]
    rw [hft, smul_smul, smul_smul, show x - a - (x - a) * u = (x - a) * (1 - u) by ring,
      Real.mul_rpow hL.le hu1.le, Real.mul_rpow hL.le hu0.le]
    congr 1
    calc (x - a) ^ (α - 1) * (1 - u) ^ (α - 1) * ((x - a) ^ (-μ) * u ^ (-μ))
        = ((x - a) ^ (α - 1) * (x - a) ^ (-μ)) * ((1 - u) ^ (α - 1) * u ^ (-μ)) := by ring
      _ = _ := by rw [← Real.rpow_add hL, sub_eq_add_neg (α - 1) μ]
  rw [hcongr, smul_smul, smul_smul]
  congr 1
  calc (Real.Gamma α)⁻¹ * (x - a) * (x - a) ^ (α - 1 - μ)
      = (Real.Gamma α)⁻¹ * ((x - a) ^ (1 : ℝ) * (x - a) ^ (α - 1 - μ)) := by
        rw [Real.rpow_one, mul_assoc]
    _ = _ := by rw [← Real.rpow_add hL, show (1 : ℝ) + (α - 1 - μ) = α - μ by ring, div_eq_inv_mul]

/-- Mapping property: for $\alpha > 0$ and $\mu < 1$, $I_{a^+}^\alpha$ maps $C_\mu([a, b]; E)$
into $C_\mu([a, b]; E)$. -/
theorem memWeightedContinuousOn_riemannLiouvilleIntegral
    {α μ a b : ℝ} {f : ℝ → E}
    (hα : 0 < α) (hμ : μ < 1) (hf : MemWeightedContinuousOn μ a b f) :
    MemWeightedContinuousOn μ a b (riemannLiouvilleIntegral α a f) := by
  rcases le_or_gt b a with hba | hab
  · exact ⟨fun _ ↦ 0, continuousOn_const, fun x hx ↦ False.elim ((hx.1.trans_le hx.2).not_ge hba)⟩
  · obtain ⟨H, hH_cont, hH_eq⟩ :=
      exists_continuous_profile_riemannLiouvilleIntegral hα hμ hab.le hf
    exact ⟨fun x ↦ ((x - a) ^ α / Real.Gamma α) • H x,
      (((continuousOn_id.sub continuousOn_const).rpow_const fun _ _ ↦ Or.inr hα.le).div_const _)
        |>.smul hH_cont.continuousOn,
      fun x hx ↦ by
        dsimp only; rw [hH_eq x hx, smul_smul]
        congr 1; rw [mul_div_assoc', ← Real.rpow_add (sub_pos.mpr hx.1), add_sub_cancel]⟩

/-- Boundedness of $I_{a^+}^\alpha$ on $C_\mu([a, b]; E)$: for $\alpha > 0$, $\mu < 1$, and $a < b$,
$\|I_{a^+}^\alpha f\|_{C_\mu[a, b]} \le
\frac{\Gamma(1 - \mu)}{\Gamma(1 - \mu + \alpha)} (b - a)^\alpha \|f\|_{C_\mu[a, b]}$. -/
theorem weightedContinuousNorm_riemannLiouvilleIntegral_le
    {α μ a b : ℝ} {f : ℝ → E}
    (hα : 0 < α) (hμ : μ < 1) (hab : a < b) (hf : MemWeightedContinuousOn μ a b f) :
    weightedContinuousNorm μ a b (riemannLiouvilleIntegral α a f) ≤
      Real.Gamma (1 - μ) / Real.Gamma (1 - μ + α) * (b - a) ^ α *
        weightedContinuousNorm μ a b f := by
  have hG1 : 0 < Real.Gamma (1 - μ) := Real.Gamma_pos_of_pos (by linarith)
  have hG2 : 0 < Real.Gamma (1 - μ + α) := Real.Gamma_pos_of_pos (by linarith)
  have hM : 0 ≤ weightedContinuousNorm μ a b f := weightedContinuousNorm_nonneg μ a b f
  exact (weightedContinuousNorm_le_iff (memWeightedContinuousOn_riemannLiouvilleIntegral hα hμ hf)
    (mul_nonneg (mul_nonneg (div_nonneg hG1.le hG2.le)
      (Real.rpow_nonneg (sub_pos.mpr hab).le _)) hM)).mpr fun x hx ↦
    (norm_rpow_smul_riemannLiouvilleIntegral_le hα hμ hf hx).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (sub_pos.mpr hx.1).le (sub_le_sub_right hx.2 a) hα.le)
        (div_nonneg hG1.le hG2.le)) hM)

/-- Smoothing into $C_0([a, b]; E)$: for $\alpha > 0$, $\mu < 1$, and $\mu \le \alpha$,
$I_{a^+}^\alpha$ maps $C_\mu([a, b]; E)$ into $C_0([a, b]; E)$. -/
theorem memWeightedContinuousOn_zero_riemannLiouvilleIntegral
    {α μ a b : ℝ} {f : ℝ → E}
    (hα : 0 < α) (hμ : μ < 1) (hμα : μ ≤ α) (hf : MemWeightedContinuousOn μ a b f) :
    MemWeightedContinuousOn 0 a b (riemannLiouvilleIntegral α a f) := by
  rcases le_or_gt b a with hba | hab
  · exact ⟨fun _ ↦ 0, continuousOn_const, fun x hx ↦ False.elim ((hx.1.trans_le hx.2).not_ge hba)⟩
  · obtain ⟨H, hH_cont, hH_eq⟩ :=
      exists_continuous_profile_riemannLiouvilleIntegral hα hμ hab.le hf
    exact ⟨fun x ↦ ((x - a) ^ (α - μ) / Real.Gamma α) • H x,
      (((continuousOn_id.sub continuousOn_const).rpow_const
        fun _ _ ↦ Or.inr (sub_nonneg.mpr hμα)).div_const _).smul hH_cont.continuousOn,
      fun x hx ↦ by dsimp only; rw [Real.rpow_zero, one_smul, hH_eq x hx]⟩

/-- Quantitative $C_0$-norm bound for $I_{a^+}^\alpha : C_\mu([a, b]; E) \to C_0([a, b]; E)$:
for $\alpha > 0$, $\mu < 1$, $\mu \le \alpha$, and $a < b$,
$\|I_{a^+}^\alpha f\|_{C_0[a, b]} \le
\frac{\Gamma(1 - \mu)}{\Gamma(1 - \mu + \alpha)} (b - a)^{\alpha - \mu} \|f\|_{C_\mu[a, b]}$. -/
theorem weightedContinuousNorm_zero_riemannLiouvilleIntegral_le
    {α μ a b : ℝ} {f : ℝ → E}
    (hα : 0 < α) (hμ : μ < 1) (hμα : μ ≤ α) (hab : a < b)
    (hf : MemWeightedContinuousOn μ a b f) :
    weightedContinuousNorm 0 a b (riemannLiouvilleIntegral α a f) ≤
      Real.Gamma (1 - μ) / Real.Gamma (1 - μ + α) * (b - a) ^ (α - μ) *
        weightedContinuousNorm μ a b f := by
  have hG1 : 0 < Real.Gamma (1 - μ) := Real.Gamma_pos_of_pos (by linarith)
  have hG2 : 0 < Real.Gamma (1 - μ + α) := Real.Gamma_pos_of_pos (by linarith)
  have hM : 0 ≤ weightedContinuousNorm μ a b f := weightedContinuousNorm_nonneg μ a b f
  exact (weightedContinuousNorm_le_iff
    (memWeightedContinuousOn_zero_riemannLiouvilleIntegral hα hμ hμα hf)
    (mul_nonneg (mul_nonneg (div_nonneg hG1.le hG2.le)
      (Real.rpow_nonneg (sub_pos.mpr hab).le _)) hM)).mpr fun x hx ↦ by
    rw [Real.rpow_zero, one_smul]
    exact (norm_riemannLiouvilleIntegral_le_of_memWeightedContinuousOn hα hμ hf hx).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (sub_pos.mpr hx.1).le (sub_le_sub_right hx.2 a) (sub_nonneg.mpr hμα))
        (div_nonneg hG1.le hG2.le)) hM)

/-- Continuity on $[a, b]$ when $\mu < \alpha$: for $\alpha > 0$, $\mu < 1$, and $\mu < \alpha$,
$I_{a^+}^\alpha f$ is continuous on $[a, b]$ (vanishing continuously at $a$). -/
theorem continuousOn_Icc_riemannLiouvilleIntegral_of_lt
    {α μ a b : ℝ} {f : ℝ → E}
    (hα : 0 < α) (hμ : μ < 1) (hμα : μ < α) (hf : MemWeightedContinuousOn μ a b f) :
    ContinuousOn (riemannLiouvilleIntegral α a f) (Icc a b) := by
  rcases lt_or_ge b a with hba | hab
  · rw [Icc_eq_empty_of_lt hba]; exact continuousOn_empty _
  · rcases hab.eq_or_lt with rfl | hlt
    · simp [continuousOn_singleton]
    · obtain ⟨H, hH_cont, hH_eq⟩ :=
        exists_continuous_profile_riemannLiouvilleIntegral hα hμ hlt.le hf
      exact ((((continuousOn_id.sub continuousOn_const).rpow_const
        fun _ _ ↦ Or.inr (sub_pos.mpr hμα).le).div_const _).smul hH_cont.continuousOn).congr
        fun x hx ↦ hx.1.eq_or_lt.elim
          (fun h ↦ by subst h; simp [Real.zero_rpow (sub_pos.mpr hμα).ne'])
          fun hax ↦ hH_eq x ⟨hax, hx.2⟩

end WeightedRiemannLiouville

/-! ### Semigroup Identity, Injectivity, and Fractional FTC on Weighted Spaces -/

section WeightedFractionalCalculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
private lemma tendsto_riemannLiouvilleIntegral_approx
    {γ μ a b y M : ℝ} {f g : ℝ → E}
    (hγ : 0 < γ) (hμ0 : 0 < μ) (hμ1 : μ < 1) (hy : y ∈ Ioc a b)
    (hfg : ∀ t ∈ Ioc a b, g t = (t - a) ^ μ • f t)
    (hg_cont : ContinuousOn g (Icc a b)) (hM : ∀ t ∈ Icc a b, ‖g t‖ ≤ M) :
    Tendsto (fun n : ℕ ↦ riemannLiouvilleIntegral γ a
        (fun t ↦ (t - a + ((n : ℝ) + 1)⁻¹) ^ (-μ) • g t) y)
      atTop (𝓝 (riemannLiouvilleIntegral γ a f y)) := by
  have hG : 0 < Real.Gamma γ := Real.Gamma_pos_of_pos hγ
  have hbeta : IntegrableOn
      (fun t : ℝ ↦ (M / Real.Gamma γ) * ((t - a) ^ ((1 - μ) - 1) * (y - t) ^ (γ - 1))) (Ioo a y) :=
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hy.1.le).mp
      (intervalIntegrable_sub_rpow_mul_sub_rpow (by linarith) hγ hy.1.le)).const_mul _
  simp_rw [riemannLiouvilleIntegral_def]
  refine tendsto_integral_of_dominated_convergence
    (fun t : ℝ ↦ (M / Real.Gamma γ) * ((t - a) ^ ((1 - μ) - 1) * (y - t) ^ (γ - 1)))
    (fun n ↦ (((((continuousOn_const (s := Ioo a y)).sub continuousOn_id).rpow_const
        fun t ht ↦ Or.inl (sub_pos.mpr ht.2).ne').div_const _).smul
      (((((continuousOn_id (s := Ioo a y)).sub continuousOn_const).add
          continuousOn_const).rpow_const fun t ht ↦ Or.inl (by
          have hta : 0 < t - a := sub_pos.mpr ht.1
          have hε : 0 < ((n : ℝ) + 1)⁻¹ := by positivity
          change t - a + ((n : ℝ) + 1)⁻¹ ≠ 0; linarith)).smul
        (hg_cont.mono (Ioo_subset_Icc_self.trans (Icc_subset_Icc_right hy.2)))))
      |>.aestronglyMeasurable measurableSet_Ioo) hbeta ?_ ?_
  · intro n
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have hta : 0 < t - a := sub_pos.mpr ht.1
    have hyt : 0 < y - t := sub_pos.mpr ht.2
    have hε : 0 < ((n : ℝ) + 1)⁻¹ := by positivity
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul
      (Real.rpow_le_rpow_of_nonpos hta (by linarith) (by linarith))
      (hM t ⟨ht.1.le, ht.2.le.trans hy.2⟩) (norm_nonneg _) (Real.rpow_nonneg hta.le _))
      (by positivity)).trans_eq (by rw [show (1 : ℝ) - μ - 1 = -μ by ring]; ring)
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have hta : 0 < t - a := sub_pos.mpr ht.1
    rw [← rpow_neg_smul_rpow_smul hta (f t), ← hfg t ⟨ht.1, ht.2.le.trans hy.2⟩]
    have hε_lim : Tendsto (fun n : ℕ ↦ t - a + ((n : ℝ) + 1)⁻¹) atTop (𝓝 (t - a)) := by
      simp_rw [← one_div]
      simpa using (tendsto_const_nhds (x := t - a)).add
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    exact tendsto_const_nhds.smul ((hε_lim.rpow_const (Or.inl hta.ne')).smul tendsto_const_nhds)

/-- **Riemann–Liouville fractional semigroup theorem on $C_\mu([a, b]; E)$**: on a real Banach
space $E$, for $\alpha > 0$, $\beta > 0$, $\mu < 1$, $f \in C_\mu([a, b]; E)$, and $x \in [a, b]$,
$(I_{a^+}^\alpha (I_{a^+}^\beta f))(x) = (I_{a^+}^{\alpha + \beta} f)(x)$. -/
theorem riemannLiouvilleIntegral_comp_of_memWeightedContinuousOn
    {α β μ a b x : ℝ} {f : ℝ → E}
    (hα : 0 < α) (hβ : 0 < β) (hμ : μ < 1)
    (hf : MemWeightedContinuousOn μ a b f) (hx : x ∈ Icc a b) :
    riemannLiouvilleIntegral α a (riemannLiouvilleIntegral β a f) x =
      riemannLiouvilleIntegral (α + β) a f x := by
  rcases hx.1.eq_or_lt with rfl | hax
  · simp
  · obtain ⟨g, hg, hfg⟩ := hf
    rcases le_or_gt μ 0 with hμ0 | hμ0
    · let f₀ : ℝ → E := fun t ↦ (t - a) ^ (-μ) • g t
      have hf₀_cont : ContinuousOn f₀ (Icc a b) :=
        ((continuousOn_id.sub continuousOn_const).rpow_const
          fun _ _ ↦ Or.inr (neg_nonneg.mpr hμ0)).smul hg
      have hf₀_eq : EqOn f₀ f (Ioc a b) := fun t ht ↦ by
        dsimp only [f₀]; rw [hfg t ht, rpow_neg_smul_rpow_smul (sub_pos.mpr ht.1)]
      rw [riemannLiouvilleIntegral_congr (g := riemannLiouvilleIntegral β a f₀) fun t ht ↦
          riemannLiouvilleIntegral_congr fun s hs ↦
            (hf₀_eq ⟨hs.1, hs.2.le.trans (ht.2.le.trans hx.2)⟩).symm,
        riemannLiouvilleIntegral_congr (g := f₀) fun t ht ↦
          (hf₀_eq ⟨ht.1, ht.2.le.trans hx.2⟩).symm,
        riemannLiouvilleIntegral_riemannLiouvilleIntegral hα hβ hf₀_cont hx]
    · obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
      have hM_nn : 0 ≤ M := (norm_nonneg (g a)).trans (hM a ⟨le_rfl, hax.le.trans hx.2⟩)
      let fn : ℕ → ℝ → E := fun n t ↦ (t - a + ((n : ℝ) + 1)⁻¹) ^ (-μ) • g t
      have hfn_cont : ∀ n, ContinuousOn (fn n) (Icc a b) := fun n ↦
        (((continuousOn_id (s := Icc a b)).sub continuousOn_const).add
          continuousOn_const).rpow_const (fun t ht ↦ Or.inl (by
            have hε : 0 < ((n : ℝ) + 1)⁻¹ := by positivity
            change t - a + ((n : ℝ) + 1)⁻¹ ≠ 0; linarith [ht.1])) |>.smul hg
      have hfn_mem : ∀ n, MemWeightedContinuousOn μ a b (fn n) := fun n ↦
        MemWeightedContinuousOn.of_continuousOn hμ0.le (hfn_cont n)
      have hfn_norm : ∀ n, weightedContinuousNorm μ a b (fn n) ≤ M := fun n ↦
        (weightedContinuousNorm_le_iff (hfn_mem n) hM_nn).mpr fun t ht ↦ by
          have hta : 0 < t - a := sub_pos.mpr ht.1
          have hε : 0 < ((n : ℝ) + 1)⁻¹ := by positivity
          dsimp only [fn]; rw [smul_smul, norm_smul, Real.norm_of_nonneg (by positivity)]
          calc (t - a) ^ μ * (t - a + ((n : ℝ) + 1)⁻¹) ^ (-μ) * ‖g t‖
              ≤ (t - a) ^ μ * (t - a) ^ (-μ) * M := mul_le_mul (mul_le_mul_of_nonneg_left
                  (Real.rpow_le_rpow_of_nonpos hta (by linarith) (by linarith))
                  (Real.rpow_nonneg hta.le _)) (hM t (Ioc_subset_Icc_self ht))
                  (norm_nonneg _) (by positivity)
            _ = M := by rw [← Real.rpow_add hta, add_neg_cancel, Real.rpow_zero, one_mul]
      have hGα : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα
      let C : ℝ := Real.Gamma (1 - μ) / Real.Gamma (1 - μ + β) * M / Real.Gamma α
      have hbeta_outer : IntegrableOn
          (fun t : ℝ ↦ C * ((t - a) ^ ((1 - μ + β) - 1) * (x - t) ^ (α - 1))) (Ioo a x) :=
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le hax.le).mp
          (intervalIntegrable_sub_rpow_mul_sub_rpow (by linarith) hα hax.le)).const_mul C
      have hlim_lhs : Tendsto
          (fun n ↦ riemannLiouvilleIntegral α a (riemannLiouvilleIntegral β a (fn n)) x)
          atTop (𝓝 (riemannLiouvilleIntegral α a (riemannLiouvilleIntegral β a f) x)) := by
        simp_rw [riemannLiouvilleIntegral_def (α := α)]
        refine tendsto_integral_of_dominated_convergence
          (fun t : ℝ ↦ C * ((t - a) ^ ((1 - μ + β) - 1) * (x - t) ^ (α - 1)))
          (fun n ↦ ((((continuousOn_const (s := Ioo a x)).sub continuousOn_id).rpow_const
              fun t ht ↦ Or.inl (sub_pos.mpr ht.2).ne').div_const _).smul
            ((continuousOn_riemannLiouvilleIntegral hβ (hax.le.trans hx.2) (hfn_cont n)).mono
              (Ioo_subset_Icc_self.trans (Icc_subset_Icc_right hx.2)))
            |>.aestronglyMeasurable measurableSet_Ioo) hbeta_outer ?_ ?_
        · intro n
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
          have hta : 0 < t - a := sub_pos.mpr ht.1
          have hxt : 0 < x - t := sub_pos.mpr ht.2
          have hG1 : 0 < Real.Gamma (1 - μ) := Real.Gamma_pos_of_pos (by linarith)
          have hG2 : 0 < Real.Gamma (1 - μ + β) := Real.Gamma_pos_of_pos (by linarith)
          have hinner := (norm_riemannLiouvilleIntegral_le_of_memWeightedContinuousOn hβ hμ
            (hfn_mem n) ⟨ht.1, ht.2.le.trans hx.2⟩).trans (mul_le_mul_of_nonneg_left (hfn_norm n)
              (mul_nonneg (div_nonneg hG1.le hG2.le) (Real.rpow_nonneg hta.le _)))
          rw [norm_smul, Real.norm_of_nonneg (by positivity)]
          exact (mul_le_mul_of_nonneg_left hinner (by positivity)).trans_eq (by
            dsimp only [C]; rw [show (1 : ℝ) - μ + β - 1 = β - μ by ring]; ring)
        · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
          exact tendsto_const_nhds.smul (tendsto_riemannLiouvilleIntegral_approx hβ hμ0 hμ
            ⟨ht.1, ht.2.le.trans hx.2⟩ hfg hg hM)
      rw [show (fun n ↦ riemannLiouvilleIntegral α a (riemannLiouvilleIntegral β a (fn n)) x) =
          fun n ↦ riemannLiouvilleIntegral (α + β) a (fn n) x from
        funext fun n ↦ riemannLiouvilleIntegral_riemannLiouvilleIntegral hα hβ (hfn_cont n) hx]
        at hlim_lhs
      exact tendsto_nhds_unique hlim_lhs
        (tendsto_riemannLiouvilleIntegral_approx (add_pos hα hβ) hμ0 hμ ⟨hax, hx.2⟩ hfg hg hM)

/-- **Injectivity of $I_{a^+}^\alpha$ on $C_\mu([a, b]; E)$**: on a real Banach space $E$, for
$0 < \alpha < 1$, $\mu < 1$, and $g \in C_\mu([a, b]; E)$, if $(I_{a^+}^\alpha g)(s) = 0$ for all
$s \in (a, b]$, then $g = 0$ on $(a, b]$. -/
theorem eqOn_zero_of_riemannLiouvilleIntegral_eq_zero_of_memWeightedContinuousOn
    {α μ a b : ℝ} {g : ℝ → E}
    (hα0 : 0 < α) (hα1 : α < 1) (hμ : μ < 1)
    (hg : MemWeightedContinuousOn μ a b g)
    (hzero : ∀ s ∈ Ioc a b, riemannLiouvilleIntegral α a g s = 0) :
    EqOn g 0 (Ioc a b) := by
  have hint_zero : ∀ x ∈ Icc a b, ∫ t in a..x, g t = 0 := fun x hx ↦ by
    have hc := riemannLiouvilleIntegral_comp_of_memWeightedContinuousOn
      (sub_pos.mpr hα1) hα0 hμ hg hx
    rw [sub_add_cancel, riemannLiouvilleIntegral_one, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hx.1] at hc
    rw [← hc, riemannLiouvilleIntegral_congr (g := (0 : ℝ → E))
      fun t ht ↦ hzero t ⟨ht.1, ht.2.le.trans hx.2⟩, riemannLiouvilleIntegral_zero]
  have hIoo : ∀ x ∈ Ioo a b, g x = 0 := fun x hx ↦
    (intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable hμ (Ioo_subset_Icc_self hx))
      ((hg.continuousOn_Ioc.mono Ioo_subset_Ioc_self).stronglyMeasurableAtFilter isOpen_Ioo x hx)
      (hg.continuousOn_Ioc.continuousAt
        (mem_of_superset (isOpen_Ioo.mem_nhds hx) Ioo_subset_Ioc_self))).unique
      ((hasDerivAt_const x (0 : E)).congr_of_eventuallyEq
        (eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hx) fun y hy ↦
          hint_zero y (Ioo_subset_Icc_self hy)))
  intro x hx
  rcases hx.2.eq_or_lt with rfl | hlt
  · exact tendsto_nhds_unique ((hg.continuousOn_Ioc x ⟨hx.1, le_rfl⟩).mono_left
      (nhdsWithin_le_iff.mpr (mem_of_superset (Ioo_mem_nhdsLT hx.1) Ioo_subset_Ioc_self)))
      (tendsto_const_nhds.congr'
        (eventuallyEq_of_mem (Ioo_mem_nhdsLT hx.1) fun t ht ↦ (hIoo t ht).symm))
  · exact hIoo x ⟨hx.1, hlt⟩

private lemma riemannLiouvilleIntegral_sub_rpow_smul
    {α β a x : ℝ} (hα : 0 < α) (hβ : -1 < β) (hax : a < x) (c : E) :
    riemannLiouvilleIntegral α a (fun t ↦ (t - a) ^ β • c) x =
      (Real.Gamma (β + 1) / Real.Gamma (α + β + 1) * (x - a) ^ (α + β)) • c := by
  rw [riemannLiouvilleIntegral_def]; simp_rw [smul_smul]; rw [integral_smul_const]; congr 1
  have h2 := riemannLiouvilleIntegral_sub_rpow hα hβ hax
  rw [riemannLiouvilleIntegral_def] at h2; simpa [smul_eq_mul] using h2

private lemma riemannLiouvilleIntegral_eq_sub_of_tendsto_eqOn
    {α μ a b x : ℝ} {f d : ℝ → E} {y_a : E}
    (hα0 : 0 < α) (hα1 : α < 1) (hμ : μ < 1)
    (hf : MemWeightedContinuousOn μ a b f)
    (hdiff : ∀ t ∈ Ioo a b, DifferentiableAt ℝ (riemannLiouvilleIntegral (1 - α) a f) t)
    (hd_mem : MemWeightedContinuousOn μ a b d)
    (hd_eq : EqOn (riemannLiouvilleDeriv α a f) d (Ioo a b))
    (hlim : Tendsto (riemannLiouvilleIntegral (1 - α) a f) (𝓝[>] a) (𝓝 y_a))
    (hx : x ∈ Ioc a b) :
    riemannLiouvilleIntegral α a (riemannLiouvilleDeriv α a f) x =
      f x - ((x - a) ^ (α - 1) / Real.Gamma α) • y_a := by
  let u : ℝ → E := riemannLiouvilleIntegral (1 - α) a f
  let u_ext : ℝ → E := Function.update u a y_a
  have hab : a < b := hx.1.trans_le hx.2
  have hu_cont : ContinuousOn u (Ioc a b) :=
    (memWeightedContinuousOn_riemannLiouvilleIntegral (sub_pos.mpr hα1) hμ hf).continuousOn_Ioc
  have hu_ext_cont : ContinuousOn u_ext (Icc a b) := fun t ht ↦ by
    rcases ht.1.eq_or_lt with rfl | hat
    · rw [show Icc a b = insert a (Ioc a b) from (insert_left_Ioc hab.le).symm,
        continuousWithinAt_insert_self, ContinuousWithinAt, nhdsWithin_Ioc_eq_nhdsGT hab]
      dsimp only [u_ext]; rw [Function.update_self]
      exact hlim.congr' (eventuallyEq_of_mem (Ioc_mem_nhdsGT hab) fun s hs ↦
        (Function.update_of_ne hs.1.ne' _ _).symm)
    · have hmem : Ioc a b ∈ 𝓝[Icc a b] t :=
        Filter.mem_of_superset (Filter.inter_mem (mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hat))
          self_mem_nhdsWithin) fun s hs ↦ ⟨hs.1, hs.2.2⟩
      exact ((hu_cont t ⟨hat, ht.2⟩).mono_of_mem_nhdsWithin hmem).congr_of_eventuallyEq
        (eventuallyEq_of_mem hmem fun s hs ↦ Function.update_of_ne hs.1.ne' _ _)
        (Function.update_of_ne hat.ne' _ _)
  have hftc : ∀ s ∈ Ioc a b, ∫ t in a..s, d t = u s - y_a := fun s hs ↦ by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.1.le
      (hu_ext_cont.mono (Icc_subset_Icc_right hs.2))
      (fun t ht ↦ by
        have ht_ab : t ∈ Ioo a b := ⟨ht.1, ht.2.trans_le hs.2⟩
        rw [← hd_eq ht_ab, riemannLiouvilleDeriv_def]
        exact (hdiff t ht_ab).hasDerivAt.congr_of_eventuallyEq
          (eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht_ab) fun z hz ↦
            Function.update_of_ne hz.1.ne' _ _))
      (hd_mem.intervalIntegrable hμ (Ioc_subset_Icc_self hs))
    dsimp only [u_ext] at h
    rwa [Function.update_of_ne hs.1.ne', Function.update_self] at h
  have hterm3 : MemWeightedContinuousOn (1 - α) a b
      (fun t ↦ ((t - a) ^ (α - 1) / Real.Gamma α) • y_a) :=
    (memWeightedContinuousOn_sub_rpow_smul (δ := α) (by linarith) ((Real.Gamma α)⁻¹ • y_a)).congr
      fun _ _ ↦ by dsimp only; rw [smul_smul, div_eq_mul_inv]
  let h : ℝ → E := fun t ↦
    riemannLiouvilleIntegral α a d t - (f t - ((t - a) ^ (α - 1) / Real.Gamma α) • y_a)
  have hh_mem : MemWeightedContinuousOn (max μ (1 - α)) a b h :=
    ((memWeightedContinuousOn_riemannLiouvilleIntegral hα0 hμ hd_mem).mono_weight
      (le_max_left _ _)).sub
      ((hf.mono_weight (le_max_left _ _)).sub (hterm3.mono_weight (le_max_right _ _)))
  have hzero : ∀ s ∈ Ioc a b, riemannLiouvilleIntegral (1 - α) a h s = 0 := fun s hs ↦ by
    have hs_cc : s ∈ Icc a b := Ioc_subset_Icc_self hs
    have h1α : 0 < 1 - α := sub_pos.mpr hα1
    have hval1 : riemannLiouvilleIntegral (1 - α) a (riemannLiouvilleIntegral α a d) s =
        u s - y_a := by
      rw [riemannLiouvilleIntegral_comp_of_memWeightedContinuousOn h1α hα0 hμ hd_mem hs_cc,
        sub_add_cancel, riemannLiouvilleIntegral_one, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le hs.1.le, hftc s hs]
    have hval3 : riemannLiouvilleIntegral (1 - α) a
        (fun t ↦ ((t - a) ^ (α - 1) / Real.Gamma α) • y_a) s = y_a := by
      rw [show (fun t ↦ ((t - a) ^ (α - 1) / Real.Gamma α) • y_a) =
          fun t ↦ (t - a) ^ (α - 1) • ((Real.Gamma α)⁻¹ • y_a) from
        funext fun _ ↦ by rw [smul_smul, div_eq_mul_inv],
        riemannLiouvilleIntegral_sub_rpow_smul h1α (by linarith) hs.1,
        show α - 1 + 1 = α by ring, show 1 - α + (α - 1) + 1 = 1 by ring,
        show 1 - α + (α - 1) = 0 by ring, Real.Gamma_one, div_one, Real.rpow_zero, mul_one,
        smul_smul, mul_inv_cancel₀ (Real.Gamma_pos_of_pos hα0).ne', one_smul]
    change riemannLiouvilleIntegral (1 - α) a (riemannLiouvilleIntegral α a d -
      (f - fun t ↦ ((t - a) ^ (α - 1) / Real.Gamma α) • y_a)) s = 0
    have hint2 := riemannLiouvilleIntegrable_of_memWeightedContinuousOn h1α hμ hf hs_cc
    have hint3 := riemannLiouvilleIntegrable_of_memWeightedContinuousOn h1α (by linarith)
      hterm3 hs_cc
    rw [riemannLiouvilleIntegral_sub
      (riemannLiouvilleIntegrable_of_memWeightedContinuousOn h1α hμ
        (memWeightedContinuousOn_riemannLiouvilleIntegral hα0 hμ hd_mem) hs_cc) (hint2.sub hint3),
      riemannLiouvilleIntegral_sub hint2 hint3, hval1, hval3]
    dsimp only [u]; abel
  rw [riemannLiouvilleIntegral_congr fun t ht ↦ hd_eq ⟨ht.1, ht.2.trans_le hx.2⟩]
  exact sub_eq_zero.mp (eqOn_zero_of_riemannLiouvilleIntegral_eq_zero_of_memWeightedContinuousOn
    (sub_pos.mpr hα1) (by linarith) (max_lt hμ (by linarith)) hh_mem hzero hx)

/-- **Fractional Fundamental Theorem of Calculus (right-limit form)**: on a real Banach space $E$,
for $0 < \alpha < 1$, $\mu < 1$, $f \in C_\mu([a, b]; E)$, if $I_{a^+}^{1 - \alpha} f$ is
differentiable on $(a, b)$ with $D_{a^+}^\alpha f \in C_\mu([a, b]; E)$ and right-hand limit $y_a$
at $a^+$, then for every $x \in (a, b]$,
$(I_{a^+}^\alpha (D_{a^+}^\alpha f))(x) = f(x) - \frac{(x - a)^{\alpha - 1}}{\Gamma(\alpha)}
\bullet y_a$. -/
theorem riemannLiouvilleIntegral_riemannLiouvilleDeriv_of_tendsto
    {α μ a b x : ℝ} {f : ℝ → E} {y_a : E}
    (hα0 : 0 < α) (hα1 : α < 1) (hμ : μ < 1)
    (hf : MemWeightedContinuousOn μ a b f)
    (hdiff : ∀ t ∈ Ioo a b, DifferentiableAt ℝ (riemannLiouvilleIntegral (1 - α) a f) t)
    (hderiv : MemWeightedContinuousOn μ a b (riemannLiouvilleDeriv α a f))
    (hlim : Tendsto (riemannLiouvilleIntegral (1 - α) a f) (𝓝[>] a) (𝓝 y_a))
    (hx : x ∈ Ioc a b) :
    riemannLiouvilleIntegral α a (riemannLiouvilleDeriv α a f) x =
      f x - ((x - a) ^ (α - 1) / Real.Gamma α) • y_a :=
  riemannLiouvilleIntegral_eq_sub_of_tendsto_eqOn hα0 hα1 hμ hf hdiff hderiv
    (fun _ _ ↦ rfl) hlim hx

/-- **Fractional Fundamental Theorem of Calculus on weighted $C^1$ spaces**: on a real Banach
space $E$, for $0 < \alpha < 1$, $\mu < 1$, $f \in C_\mu([a, b]; E)$,
$I_{a^+}^{1 - \alpha} f \in C_\mu^1([a, b]; E)$, right-hand limit $y_a$ at $a^+$, and
$x \in (a, b]$,
$(I_{a^+}^\alpha (D_{a^+}^\alpha f))(x) = f(x) - \frac{(x - a)^{\alpha - 1}}{\Gamma(\alpha)}
\bullet y_a$. -/
theorem riemannLiouvilleIntegral_riemannLiouvilleDeriv_of_memWeightedContDiffOn
    {α μ a b x : ℝ} {f : ℝ → E} {y_a : E}
    (hα0 : 0 < α) (hα1 : α < 1) (hμ : μ < 1)
    (hf : MemWeightedContinuousOn μ a b f)
    (hI : MemWeightedContDiffOn 1 μ a b (riemannLiouvilleIntegral (1 - α) a f))
    (hlim : Tendsto (riemannLiouvilleIntegral (1 - α) a f) (𝓝[>] a) (𝓝 y_a))
    (hx : x ∈ Ioc a b) :
    riemannLiouvilleIntegral α a (riemannLiouvilleDeriv α a f) x =
      f x - ((x - a) ^ (α - 1) / Real.Gamma α) • y_a := by
  rw [memWeightedContDiffOn_one_iff] at hI
  exact riemannLiouvilleIntegral_riemannLiouvilleDeriv_of_tendsto hα0 hα1 hμ hf hI.2.1
    (hI.2.2.congr fun t _ ↦ (riemannLiouvilleDeriv_def α a f t).symm) hlim hx

/-- **Fractional Fundamental Theorem of Calculus via continuous extension on $[a, b]$**: on a real
Banach space $E$, for $0 < \alpha < 1$, $\mu < 1$, $f \in C_\mu([a, b]; E)$, if
$g \in C_\mu^1([a, b]; E)$ agrees with $I_{a^+}^{1 - \alpha} f$ on $(a, b]$, then for every
$x \in (a, b]$,
$(I_{a^+}^\alpha (D_{a^+}^\alpha f))(x) = f(x) - \frac{(x - a)^{\alpha - 1}}{\Gamma(\alpha)}
\bullet g(a)$. -/
theorem riemannLiouvilleIntegral_riemannLiouvilleDeriv_of_memWeightedContDiffOn_ext
    {α μ a b x : ℝ} {f g : ℝ → E}
    (hα0 : 0 < α) (hα1 : α < 1) (hμ : μ < 1)
    (hf : MemWeightedContinuousOn μ a b f)
    (hg : MemWeightedContDiffOn 1 μ a b g)
    (hge : EqOn g (riemannLiouvilleIntegral (1 - α) a f) (Ioc a b))
    (hx : x ∈ Ioc a b) :
    riemannLiouvilleIntegral α a (riemannLiouvilleDeriv α a f) x =
      f x - ((x - a) ^ (α - 1) / Real.Gamma α) • g a := by
  have hab : a < b := hx.1.trans_le hx.2
  rw [memWeightedContDiffOn_one_iff] at hg
  exact riemannLiouvilleIntegral_eq_sub_of_tendsto_eqOn hα0 hα1 hμ hf
    (fun t ht ↦ (hg.2.1 t ht).congr_of_eventuallyEq
      (eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht) fun z hz ↦ (hge (Ioo_subset_Ioc_self hz)).symm))
    hg.2.2
    (fun t ht ↦ by
      rw [riemannLiouvilleDeriv_def]
      exact (eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht) fun z hz ↦
        (hge (Ioo_subset_Ioc_self hz)).symm).deriv_eq)
    (((hg.1 a ⟨le_rfl, hab.le⟩).mono_left (nhdsGT_le_nhdsWithin_Icc hab)).congr'
      (eventuallyEq_of_mem (Ioc_mem_nhdsGT hab) hge)) hx

end WeightedFractionalCalculus

end MeasureTheory
