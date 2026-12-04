module

public import PaperLib.Analysis.Convolution.Mellin

/-!
# Extended-Real Mellin Approximate Identities and Parametric Upper Semicontinuity

This module develops extended-real Lebesgue set integrals (`MeasureTheory.erealSetIntegral`),
semicontinuous approximate-identity concentration at $0^+$ for iterated unit-interval Mellin
convolution powers (`MeasureTheory.mellinUnitConvPow`), and parametric and radial upper
semicontinuity via reverse Fatou's lemma.

## Main declarations

- `MeasureTheory.erealSetIntegral`, `MeasureTheory.erealSetIntegral_of_integrableOn`,
  `MeasureTheory.erealSetIntegral_mono_ae`: extended-real Lebesgue set integral
  $\int_S^{\overline{\mathbb{R}}} h\,\mathrm{d}\mu \in [-\infty, \infty]$, compatibility with
  Bochner set integrals, and guarded almost-everywhere monotonicity.
- `MeasureTheory.limsup_erealSetIntegral_mellinUnitConvPow_le`,
  `MeasureTheory.limsup_integral_mellinUnitConvPow_le`,
  `MeasureTheory.le_liminf_erealSetIntegral_mellinUnitConvPow`,
  `MeasureTheory.le_liminf_integral_mellinUnitConvPow`: upper- and lower-semicontinuous
  approximate-identity concentration at $0^+$ for normalized Mellin convolution powers.
- `MeasureTheory.upperSemicontinuousOn_erealSetIntegral_mul_of_nonneg`,
  `MeasureTheory.upperSemicontinuousOn_integral_mul_of_nonneg`,
  `MeasureTheory.upperSemicontinuousOn_radial_erealSetIntegral_Ioo`,
  `MeasureTheory.upperSemicontinuousOn_radial_integral_Ioo`: parametric and radial upper
  semicontinuity via reverse Fatou's lemma.
-/

public section

namespace MeasureTheory

open Set Filter Topology

open scoped ENNReal

/-! ### 4. Extended-real set integrals, approximate identities at $0^+$, and parametric USC -/

section ERealSetIntegralAndApprox

/-- Extended-real Lebesgue set integral of $h : X \to \mathbb{R}$ over $S \subseteq X$ with respect
to $\mu$:
$\int_S^{\overline{\mathbb{R}}} h\,d\mu :=
(\int_S^- \mathrm{ofReal}(h(x))\,d\mu) - (\int_S^- \mathrm{ofReal}(-h(x))\,d\mu) \in
\overline{\mathbb{R}}$. -/
noncomputable def erealSetIntegral {X : Type*} [MeasurableSpace X] (h : X → ℝ) (S : Set X)
    (μ : Measure X := by volume_tac) : EReal :=
  ((∫⁻ x in S, ENNReal.ofReal (h x) ∂μ : ℝ≥0∞) : EReal) -
    ((∫⁻ x in S, ENNReal.ofReal (-h x) ∂μ : ℝ≥0∞) : EReal)

/-- Definitional formula for `MeasureTheory.erealSetIntegral`. -/
theorem erealSetIntegral_def {X : Type*} [MeasurableSpace X] (h : X → ℝ) (S : Set X)
    (μ : Measure X) :
    erealSetIntegral h S μ =
      ((∫⁻ x in S, ENNReal.ofReal (h x) ∂μ : ℝ≥0∞) : EReal) -
        ((∫⁻ x in S, ENNReal.ofReal (-h x) ∂μ : ℝ≥0∞) : EReal) := by rfl

/-- The extended-real set integral of the zero function vanishes. -/
@[simp, grind =]
theorem erealSetIntegral_zero {X : Type*} [MeasurableSpace X] (S : Set X) (μ : Measure X) :
    erealSetIntegral 0 S μ = 0 := by simp [erealSetIntegral_def]

/-- The extended-real set integral over the empty set vanishes. -/
@[simp, grind =]
theorem erealSetIntegral_empty {X : Type*} [MeasurableSpace X] (h : X → ℝ) (μ : Measure X) :
    erealSetIntegral h ∅ μ = 0 := by simp [erealSetIntegral_def]

/-- Compatibility with the Bochner set integral when $h$ is Bochner integrable on $S$. -/
theorem erealSetIntegral_of_integrableOn {X : Type*} [MeasurableSpace X] {h : X → ℝ} {S : Set X}
    {μ : Measure X} (hh : IntegrableOn h S μ) :
    erealSetIntegral h S μ = ((∫ x in S, h x ∂μ : ℝ) : EReal) := by
  have hpos_ne : (∫⁻ x in S, ENNReal.ofReal (h x) ∂μ) ≠ ⊤ :=
    ((lintegral_ofReal_le_lintegral_eNorm h).trans_lt hh.2).ne
  have hneg_ne : (∫⁻ x in S, ENNReal.ofReal (-h x) ∂μ) ≠ ⊤ :=
    ((lintegral_ofReal_le_lintegral_eNorm (-h)).trans_lt hh.neg.2).ne
  rw [erealSetIntegral_def, integral_eq_lintegral_pos_part_sub_lintegral_neg_part hh,
    EReal.coe_sub, EReal.coe_ennreal_toReal hpos_ne, EReal.coe_ennreal_toReal hneg_ne]

/-- Null-symmetric-difference invariance of `erealSetIntegral` in the integration domain. -/
theorem erealSetIntegral_congr_set {X : Type*} [MeasurableSpace X] {h : X → ℝ} {S T : Set X}
    {μ : Measure X} (hST : S =ᵐ[μ] T) :
    erealSetIntegral h S μ = erealSetIntegral h T μ := by
  rw [erealSetIntegral_def, erealSetIntegral_def, setLIntegral_congr hST, setLIntegral_congr hST]

/-- On $\mathbb{R}$ with Lebesgue measure, `erealSetIntegral` over $[a, b]$ equals
`erealSetIntegral` over $(a, b)$. -/
theorem erealSetIntegral_Icc_eq_Ioo (h : ℝ → ℝ) (a b : ℝ) :
    erealSetIntegral h (Icc a b) volume = erealSetIntegral h (Ioo a b) volume :=
  erealSetIntegral_congr_set Ioo_ae_eq_Icc.symm

/-- Guarded negation formula for `erealSetIntegral` when at least one part of $h$ has finite lower
Lebesgue integral (avoiding the $\top - \top$ indeterminacy). -/
theorem erealSetIntegral_neg {X : Type*} [MeasurableSpace X] {h : X → ℝ} {S : Set X}
    {μ : Measure X}
    (hfin : (∫⁻ x in S, ENNReal.ofReal (h x) ∂μ) ≠ ⊤ ∨
      (∫⁻ x in S, ENNReal.ofReal (-h x) ∂μ) ≠ ⊤) :
    erealSetIntegral (-h) S μ = -erealSetIntegral h S μ := by
  rw [erealSetIntegral_def, erealSetIntegral_def]; simp only [Pi.neg_apply, neg_neg]
  rcases hfin with hp | hn
  · rw [EReal.neg_sub (Or.inl (EReal.coe_ennreal_ne_bot _))
      (Or.inl (EReal.coe_ennreal_eq_top_iff.not.mpr hp)), add_comm, ← sub_eq_add_neg]
  · rw [EReal.neg_sub (Or.inl (EReal.coe_ennreal_ne_bot _))
      (Or.inr (EReal.coe_ennreal_eq_top_iff.not.mpr hn)), add_comm, ← sub_eq_add_neg]

/-- Guarded almost-everywhere monotonicity of `erealSetIntegral`: when $h_1 \le h_2$ $\mu|_S$-a.e.
and either $\int_S^- \mathrm{ofReal}(-h_1)\,d\mu \ne \top$ or
$\int_S^- \mathrm{ofReal}(h_2)\,d\mu \ne \top$ (avoiding $\top - \top$),
$\int_S^{\overline{\mathbb{R}}} h_1\,d\mu \le \int_S^{\overline{\mathbb{R}}} h_2\,d\mu$. -/
theorem erealSetIntegral_mono_ae {X : Type*} [MeasurableSpace X] {h₁ h₂ : X → ℝ} {S : Set X}
    {μ : Measure X} (hle : ∀ᵐ x ∂μ.restrict S, h₁ x ≤ h₂ x)
    (hfin : (∫⁻ x in S, ENNReal.ofReal (-h₁ x) ∂μ) ≠ ⊤ ∨
      (∫⁻ x in S, ENNReal.ofReal (h₂ x) ∂μ) ≠ ⊤) :
    erealSetIntegral h₁ S μ ≤ erealSetIntegral h₂ S μ := by
  rw [erealSetIntegral_def, erealSetIntegral_def]
  set P₁ : ℝ≥0∞ := ∫⁻ x in S, ENNReal.ofReal (h₁ x) ∂μ
  set N₁ : ℝ≥0∞ := ∫⁻ x in S, ENNReal.ofReal (-h₁ x) ∂μ
  set P₂ : ℝ≥0∞ := ∫⁻ x in S, ENNReal.ofReal (h₂ x) ∂μ
  set N₂ : ℝ≥0∞ := ∫⁻ x in S, ENNReal.ofReal (-h₂ x) ∂μ
  have ha : P₁ ≤ P₂ := lintegral_mono_ae (hle.mono fun _ hx ↦ ENNReal.ofReal_le_ofReal hx)
  have hb : N₂ ≤ N₁ :=
    lintegral_mono_ae (hle.mono fun _ hx ↦ ENNReal.ofReal_le_ofReal (neg_le_neg hx))
  rcases hfin with hN₁ | hP₂
  · rw [← EReal.coe_ennreal_toReal hN₁, ← EReal.coe_ennreal_toReal (ne_top_of_le_ne_top hN₁ hb)]
    exact EReal.sub_le_sub (EReal.coe_ennreal_le_coe_ennreal_iff.mpr ha)
      (EReal.coe_le_coe_iff.mpr (ENNReal.toReal_mono hN₁ hb))
  · rw [← EReal.coe_ennreal_toReal (ne_top_of_le_ne_top hP₂ ha), ← EReal.coe_ennreal_toReal hP₂]
    exact EReal.sub_le_sub (EReal.coe_le_coe_iff.mpr (ENNReal.toReal_mono hP₂ ha))
      (EReal.coe_ennreal_le_coe_ennreal_iff.mpr hb)

private lemma ereal_le_coe_of_forall_pos_le_add {z : EReal} {c : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → z ≤ ((c + ε : ℝ) : EReal)) :
    z ≤ (c : EReal) := by
  cases z with
  | bot => exact bot_le
  | top => exact False.elim ((EReal.coe_lt_top (c + 1)).not_ge (h 1 zero_lt_one))
  | coe r =>
      exact EReal.coe_le_coe_iff.mpr
        (le_of_forall_pos_le_add fun ε hε ↦ EReal.coe_le_coe_iff.mp (h ε hε))

/-- Upper-semicontinuous approximate-identity concentration at $0^+$ (extended-real version): if
$p > 0$, $\varphi \in \Phi_p$ is nonnegative on $(0, 1)$ with $\int_{(0, 1)} \varphi = 1$, and
$g : \mathbb{R} \to \mathbb{R}$ is bounded above on $[0, 1]$ and upper semicontinuous within
$[0, 1]$ at $0$, then
$\limsup_{n \to \infty} \int_{[0, 1]}^{\overline{\mathbb{R}}} g(s)\,\varphi^{* n}(s)\,ds
\le g(0)$. -/
theorem limsup_erealSetIntegral_mellinUnitConvPow_le {p : ℝ} (hp : 0 < p) {φ : ℝ → ℝ}
    (hφ : MemLogWeightSpace p φ) (hφ_nonneg : ∀ t ∈ Ioo (0 : ℝ) 1, 0 ≤ φ t)
    (hφ_int : (∫ t in Ioo (0 : ℝ) 1, φ t) = 1) {g : ℝ → ℝ}
    (hg_bdd : BddAbove (g '' Icc 0 1)) (hg_usc : UpperSemicontinuousWithinAt g (Icc 0 1) 0) :
    limsup (fun n : ℕ ↦ erealSetIntegral (fun s ↦ g s * mellinUnitConvPow φ n s) (Icc 0 1) volume)
      atTop ≤ (g 0 : EReal) := by
  refine ereal_le_coe_of_forall_pos_le_add fun ε hε ↦ limsup_le_of_le (by isBoundedDefault) ?_
  obtain ⟨r, hr_pos, hr_sub⟩ :=
    Metric.mem_nhdsWithin_iff.mp (hg_usc (g 0 + ε / 2) (by linarith))
  let δ : ℝ := min (r / 2) (1 / 2)
  have hδ_pos : 0 < δ := by positivity
  have hδ_lt1 : δ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hg_near : ∀ s ∈ Ioo (0 : ℝ) δ, g s - g 0 ≤ ε / 2 := fun s hs ↦ by
    have hs_ball : s ∈ Metric.ball (0 : ℝ) r := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hs.1]
      exact (hs.2.trans_le (min_le_left _ _)).trans (half_lt_self hr_pos)
    have hs_lt : g s < g 0 + ε / 2 := hr_sub ⟨hs_ball, ⟨hs.1.le, hs.2.le.trans hδ_lt1.le⟩⟩
    linarith
  obtain ⟨K₀, hK₀⟩ := hg_bdd
  let K : ℝ := max K₀ (max 0 (-g 0)) + 1
  have hK_pos : 0 < K := by
    have : 0 ≤ max K₀ (max 0 (-g 0)) := (le_max_left 0 (-g 0)).trans (le_max_right K₀ _)
    dsimp [K]; linarith
  have hg_far : ∀ s ∈ Icc (0 : ℝ) 1, g s - g 0 ≤ 2 * K := fun s hs ↦ by
    have hK₀_le : K₀ ≤ K := (le_max_left K₀ _).trans (by dsimp [K]; linarith)
    have hneg_g0 : -g 0 ≤ K :=
      ((le_max_right 0 (-g 0)).trans (le_max_right K₀ _)).trans (by dsimp [K]; linarith)
    linarith [hK₀ ⟨s, hs, rfl⟩]
  have hev_unif := (Metric.tendstoUniformlyOn_iff.mp
    (tendstoUniformlyOn_Ico_mellinUnitConvPow hp hφ hδ_pos)) (ε / (4 * K)) (by positivity)
  filter_upwards [eventually_ge_atTop 1, hev_unif] with n hn1 hn_unif
  have hφn_int := integrableOn_Ioo_mellinUnitConvPow hp hφ n
  have hφn_one : (∫ s in Ioo (0 : ℝ) 1, mellinUnitConvPow φ n s) = 1 := by
    rw [integral_Ioo_mellinUnitConvPow hp hφ hn1, hφ_int, one_pow]
  have hsub1 : Ioo 0 δ ⊆ Ioo 0 1 := Ioo_subset_Ioo_right hδ_lt1.le
  have hsub2 : Ico δ 1 ⊆ Ioo 0 1 := fun s hs ↦ ⟨hδ_pos.trans_le hs.1, hs.2⟩
  let m₁ : ℝ → ℝ := fun s ↦ g 0 * mellinUnitConvPow φ n s
  let m₂ : ℝ → ℝ := indicator (Ioo 0 δ) fun s ↦ (ε / 2) * mellinUnitConvPow φ n s
  let m₃ : ℝ → ℝ := indicator (Ico δ 1) fun s ↦ (2 * K) * mellinUnitConvPow φ n s
  have hm₁_int : IntegrableOn m₁ (Ioo 0 1) volume := hφn_int.const_mul (g 0)
  have hm₂_int : IntegrableOn m₂ (Ioo 0 1) volume :=
    Integrable.indicator (hφn_int.const_mul (ε / 2)) measurableSet_Ioo
  have hm₃_int : IntegrableOn m₃ (Ioo 0 1) volume :=
    Integrable.indicator (hφn_int.const_mul (2 * K)) measurableSet_Ico
  have hmaj_int : IntegrableOn (fun s ↦ m₁ s + m₂ s + m₃ s) (Ioo 0 1) volume :=
    (hm₁_int.add hm₂_int).add hm₃_int
  have hpt_le : ∀ s ∈ Ioo (0 : ℝ) 1, g s * mellinUnitConvPow φ n s ≤ m₁ s + m₂ s + m₃ s := by
    intro s hs
    have hφn_nn := mellinUnitConvPow_nonneg hφ_nonneg n hs
    rcases lt_or_ge s δ with hsδ | hsδ
    · dsimp only [m₁, m₂, m₃]
      rw [indicator_of_mem (show s ∈ Ioo 0 δ from ⟨hs.1, hsδ⟩),
        indicator_of_notMem (show s ∉ Ico δ 1 from fun h ↦ hsδ.not_ge h.1), add_zero, ← add_mul]
      exact mul_le_mul_of_nonneg_right (by linarith [hg_near s ⟨hs.1, hsδ⟩]) hφn_nn
    · dsimp only [m₁, m₂, m₃]
      rw [indicator_of_notMem (show s ∉ Ioo 0 δ from fun h ↦ hsδ.not_gt h.2),
        indicator_of_mem (show s ∈ Ico δ 1 from ⟨hsδ, hs.2⟩), add_zero, ← add_mul]
      exact mul_le_mul_of_nonneg_right (by linarith [hg_far s ⟨hs.1.le, hs.2.le⟩]) hφn_nn
  have hmaj_fin : (∫⁻ s in Ioo (0 : ℝ) 1, ENNReal.ofReal (m₁ s + m₂ s + m₃ s)) ≠ ⊤ :=
    ((lintegral_ofReal_le_lintegral_eNorm _).trans_lt hmaj_int.2).ne
  have hereal_le :
      erealSetIntegral (fun s ↦ g s * mellinUnitConvPow φ n s) (Icc 0 1) volume ≤
        ((∫ s in Ioo (0 : ℝ) 1, (m₁ s + m₂ s + m₃ s) : ℝ) : EReal) := by
    rw [erealSetIntegral_Icc_eq_Ioo, ← erealSetIntegral_of_integrableOn hmaj_int]
    exact erealSetIntegral_mono_ae
      ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ hpt_le s hs) (Or.inr hmaj_fin)
  refine hereal_le.trans (EReal.coe_le_coe_iff.mpr ?_)
  have hint_m₁ : (∫ s in Ioo (0 : ℝ) 1, m₁ s) = g 0 := by
    dsimp only [m₁]; rw [integral_const_mul, hφn_one, mul_one]
  have hint_m₂ : (∫ s in Ioo (0 : ℝ) 1, m₂ s) ≤ ε / 2 := by
    dsimp only [m₂]
    rw [setIntegral_indicator measurableSet_Ioo, inter_eq_self_of_subset_right hsub1,
      integral_const_mul]
    have hle1 : (∫ s in Ioo 0 δ, mellinUnitConvPow φ n s) ≤ 1 :=
      hφn_one ▸ setIntegral_mono_set hφn_int
        ((ae_restrict_mem measurableSet_Ioo).mono fun _ hs ↦
          mellinUnitConvPow_nonneg hφ_nonneg n hs) (Eventually.of_forall hsub1)
    nlinarith
  have hint_m₃ : (∫ s in Ioo (0 : ℝ) 1, m₃ s) ≤ ε / 2 := by
    dsimp only [m₃]
    rw [setIntegral_indicator measurableSet_Ico, inter_eq_self_of_subset_right hsub2,
      integral_const_mul]
    have hle_const : (∫ s in Ico δ 1, mellinUnitConvPow φ n s) ≤ ∫ _ in Ico δ 1, (ε / (4 * K)) :=
      setIntegral_mono_on (hφn_int.mono_set hsub2) (integrableOn_const (by simp))
        measurableSet_Ico fun s hs ↦ by
          have hdist := hn_unif s hs; rw [Pi.zero_apply, Real.dist_eq, zero_sub, abs_neg] at hdist
          exact (le_abs_self _).trans hdist.le
    rw [setIntegral_const, Real.volume_real_Ico_of_le hδ_lt1.le, smul_eq_mul] at hle_const
    have hmul := mul_le_mul_of_nonneg_left hle_const (by positivity : 0 ≤ 2 * K)
    have hrhs : (2 * K) * ((1 - δ) * (ε / (4 * K))) = (1 - δ) * (ε / 2) := by
      field_simp [hK_pos.ne']; ring
    linarith [show (1 - δ) * (ε / 2) ≤ ε / 2 by nlinarith]
  have hm12 : IntegrableOn (fun s ↦ m₁ s + m₂ s) (Ioo 0 1) volume := hm₁_int.add hm₂_int
  have hsum_eq : (∫ s in Ioo (0 : ℝ) 1, (m₁ s + m₂ s + m₃ s)) =
      (∫ s in Ioo (0 : ℝ) 1, m₁ s) + (∫ s in Ioo (0 : ℝ) 1, m₂ s) +
        (∫ s in Ioo (0 : ℝ) 1, m₃ s) := by
    rw [integral_add hm12 hm₃_int, integral_add hm₁_int hm₂_int]
  linarith

private lemma integrableOn_Ioo_mul_mellinUnitConvPow_of_abs_le {p M : ℝ} (hp : 0 < p)
    {φ g : ℝ → ℝ} (hφ : MemLogWeightSpace p φ)
    (hg_meas : AEStronglyMeasurable g (volume.restrict (Ioo 0 1)))
    (hg_abs : ∀ s ∈ Icc (0 : ℝ) 1, |g s| ≤ M) (n : ℕ) :
    IntegrableOn (fun s ↦ g s * mellinUnitConvPow φ n s) (Ioo 0 1) volume := by
  have hφn := integrableOn_Ioo_mellinUnitConvPow hp hφ n
  refine Integrable.mono' (hφn.norm.const_mul M) (hg_meas.mul hφn.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hg_abs s ⟨hs.1.le, hs.2.le⟩) (abs_nonneg _)

/-- Upper-semicontinuous approximate-identity concentration at $0^+$ (real Bochner version) under
two-sided boundedness on $[0, 1]$. -/
theorem limsup_integral_mellinUnitConvPow_le {p : ℝ} (hp : 0 < p) {φ : ℝ → ℝ}
    (hφ : MemLogWeightSpace p φ) (hφ_nonneg : ∀ t ∈ Ioo (0 : ℝ) 1, 0 ≤ φ t)
    (hφ_int : (∫ t in Ioo (0 : ℝ) 1, φ t) = 1) {g : ℝ → ℝ}
    (hg_meas : AEStronglyMeasurable g (volume.restrict (Ioo 0 1)))
    (hg_bddAbove : BddAbove (g '' Icc 0 1)) (hg_bddBelow : BddBelow (g '' Icc 0 1))
    (hg_usc : UpperSemicontinuousWithinAt g (Icc 0 1) 0) :
    limsup (fun n : ℕ ↦ ∫ s in Ioo (0 : ℝ) 1, g s * mellinUnitConvPow φ n s) atTop ≤ g 0 := by
  obtain ⟨M, hM⟩ := (isBounded_iff_bddBelow_bddAbove.mpr ⟨hg_bddBelow, hg_bddAbove⟩).exists_norm_le
  have hg_abs : ∀ s ∈ Icc (0 : ℝ) 1, |g s| ≤ M := fun s hs ↦ hM _ ⟨s, hs, rfl⟩
  have hint_n := integrableOn_Ioo_mul_mellinUnitConvPow_of_abs_le hp hφ hg_meas hg_abs
  have hbdd_below : IsBoundedUnder (· ≥ ·) atTop
      (fun n : ℕ ↦ ∫ s in Ioo (0 : ℝ) 1, g s * mellinUnitConvPow φ n s) := by
    refine ⟨-M, eventually_map.mpr ?_⟩; filter_upwards [eventually_ge_atTop 1] with n hn1
    have hφn_one : (∫ s in Ioo (0 : ℝ) 1, mellinUnitConvPow φ n s) = 1 := by
      rw [integral_Ioo_mellinUnitConvPow hp hφ hn1, hφ_int, one_pow]
    exact (by rw [integral_const_mul, hφn_one, mul_one] :
      -M = ∫ s in Ioo (0 : ℝ) 1, (-M) * mellinUnitConvPow φ n s).trans_le
      (setIntegral_mono_on ((integrableOn_Ioo_mellinUnitConvPow hp hφ n).const_mul (-M))
        (hint_n n) measurableSet_Ioo fun s hs ↦
        mul_le_mul_of_nonneg_right (neg_le_of_abs_le (hg_abs s ⟨hs.1.le, hs.2.le⟩))
          (mellinUnitConvPow_nonneg hφ_nonneg n hs))
  have hereal := limsup_erealSetIntegral_mellinUnitConvPow_le hp hφ hφ_nonneg hφ_int
    hg_bddAbove hg_usc
  have heq_seq : (fun n : ℕ ↦
      erealSetIntegral (fun s ↦ g s * mellinUnitConvPow φ n s) (Icc 0 1) volume) =
      fun n : ℕ ↦ ((∫ s in Ioo (0 : ℝ) 1, g s * mellinUnitConvPow φ n s : ℝ) : EReal) := by
    ext n; rw [erealSetIntegral_Icc_eq_Ioo, erealSetIntegral_of_integrableOn (hint_n n)]
  rw [heq_seq] at hereal
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hev := eventually_lt_of_limsup_lt
    (hereal.trans_lt (EReal.coe_lt_coe_iff.mpr (by linarith) : (g 0 : EReal) < ↑(g 0 + ε)))
  exact limsup_le_of_le hbdd_below.isCoboundedUnder_le
    (hev.mono fun _ hn ↦ (EReal.coe_lt_coe_iff.mp hn).le)

/-- Dual lower-semicontinuous approximate-identity concentration at $0^+$ (extended-real version):
if $p > 0$, $\varphi \in \Phi_p$ is nonnegative on $(0, 1)$ with $\int_{(0, 1)} \varphi = 1$, and
$g : \mathbb{R} \to \mathbb{R}$ is bounded below on $[0, 1]$ and lower semicontinuous within
$[0, 1]$ at $0$, then
$g(0) \le \liminf_{n \to \infty} \int_{[0, 1]}^{\overline{\mathbb{R}}} g(s)\,\varphi^{* n}(s)\,ds$.
-/
theorem le_liminf_erealSetIntegral_mellinUnitConvPow {p : ℝ} (hp : 0 < p) {φ : ℝ → ℝ}
    (hφ : MemLogWeightSpace p φ) (hφ_nonneg : ∀ t ∈ Ioo (0 : ℝ) 1, 0 ≤ φ t)
    (hφ_int : (∫ t in Ioo (0 : ℝ) 1, φ t) = 1) {g : ℝ → ℝ}
    (hg_bdd : BddBelow (g '' Icc 0 1)) (hg_lsc : LowerSemicontinuousWithinAt g (Icc 0 1) 0) :
    (g 0 : EReal) ≤
      liminf (fun n : ℕ ↦ erealSetIntegral (fun s ↦ g s * mellinUnitConvPow φ n s) (Icc 0 1) volume)
        atTop := by
  obtain ⟨A, hA⟩ := hg_bdd
  have hlimsup := limsup_erealSetIntegral_mellinUnitConvPow_le hp hφ hφ_nonneg hφ_int
    ⟨-A, by rintro _ ⟨s, hs, rfl⟩; exact neg_le_neg (hA ⟨s, hs, rfl⟩)⟩ hg_lsc.neg
  have hneg_seq : (fun n : ℕ ↦
      erealSetIntegral (fun s ↦ (-g) s * mellinUnitConvPow φ n s) (Icc 0 1) volume) =
      -(fun n : ℕ ↦ erealSetIntegral (fun s ↦ g s * mellinUnitConvPow φ n s) (Icc 0 1) volume) := by
    ext n
    rw [Pi.neg_apply, erealSetIntegral_Icc_eq_Ioo, erealSetIntegral_Icc_eq_Ioo,
      show (fun s ↦ (-g) s * mellinUnitConvPow φ n s) =
        -(fun s ↦ g s * mellinUnitConvPow φ n s) by ext; simp [neg_mul]]
    refine erealSetIntegral_neg (Or.inr ?_)
    have hφn_int := (integrableOn_Ioo_mellinUnitConvPow hp hφ n).const_mul (max (-A) 0)
    refine ne_top_of_le_ne_top (((lintegral_ofReal_le_lintegral_eNorm _).trans_lt hφn_int.2).ne)
      (lintegral_mono_ae ?_)
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    rw [neg_mul_eq_neg_mul]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      ((neg_le_neg (hA ⟨s, ⟨hs.1.le, hs.2.le⟩, rfl⟩)).trans (le_max_left (-A) 0))
      (mellinUnitConvPow_nonneg hφ_nonneg n hs))
  rw [hneg_seq, EReal.limsup_neg] at hlimsup
  exact EReal.neg_le_neg_iff.mp (by simpa using hlimsup)

/-- Dual lower-semicontinuous approximate-identity concentration at $0^+$ (real Bochner version)
under two-sided boundedness on $[0, 1]$. -/
theorem le_liminf_integral_mellinUnitConvPow {p : ℝ} (hp : 0 < p) {φ : ℝ → ℝ}
    (hφ : MemLogWeightSpace p φ) (hφ_nonneg : ∀ t ∈ Ioo (0 : ℝ) 1, 0 ≤ φ t)
    (hφ_int : (∫ t in Ioo (0 : ℝ) 1, φ t) = 1) {g : ℝ → ℝ}
    (hg_meas : AEStronglyMeasurable g (volume.restrict (Ioo 0 1)))
    (hg_bddBelow : BddBelow (g '' Icc 0 1)) (hg_bddAbove : BddAbove (g '' Icc 0 1))
    (hg_lsc : LowerSemicontinuousWithinAt g (Icc 0 1) 0) :
    g 0 ≤ liminf (fun n : ℕ ↦ ∫ s in Ioo (0 : ℝ) 1, g s * mellinUnitConvPow φ n s) atTop := by
  obtain ⟨M, hM⟩ := (isBounded_iff_bddBelow_bddAbove.mpr ⟨hg_bddBelow, hg_bddAbove⟩).exists_norm_le
  have hg_abs : ∀ s ∈ Icc (0 : ℝ) 1, |g s| ≤ M := fun s hs ↦ hM _ ⟨s, hs, rfl⟩
  have hint_n := integrableOn_Ioo_mul_mellinUnitConvPow_of_abs_le hp hφ hg_meas hg_abs
  have hbdd_above : IsBoundedUnder (· ≤ ·) atTop
      (fun n : ℕ ↦ ∫ s in Ioo (0 : ℝ) 1, g s * mellinUnitConvPow φ n s) := by
    refine ⟨M, eventually_map.mpr ?_⟩; filter_upwards [eventually_ge_atTop 1] with n hn1
    have hφn_one : (∫ s in Ioo (0 : ℝ) 1, mellinUnitConvPow φ n s) = 1 := by
      rw [integral_Ioo_mellinUnitConvPow hp hφ hn1, hφ_int, one_pow]
    exact (setIntegral_mono_on (hint_n n) ((integrableOn_Ioo_mellinUnitConvPow hp hφ n).const_mul M)
      measurableSet_Ioo fun s hs ↦
      mul_le_mul_of_nonneg_right ((le_abs_self (g s)).trans (hg_abs s ⟨hs.1.le, hs.2.le⟩))
        (mellinUnitConvPow_nonneg hφ_nonneg n hs)).trans_eq
      (by rw [integral_const_mul, hφn_one, mul_one])
  have hereal := le_liminf_erealSetIntegral_mellinUnitConvPow hp hφ hφ_nonneg hφ_int
    hg_bddBelow hg_lsc
  have heq_seq : (fun n : ℕ ↦
      erealSetIntegral (fun s ↦ g s * mellinUnitConvPow φ n s) (Icc 0 1) volume) =
      fun n : ℕ ↦ ((∫ s in Ioo (0 : ℝ) 1, g s * mellinUnitConvPow φ n s : ℝ) : EReal) := by
    ext n; rw [erealSetIntegral_Icc_eq_Ioo, erealSetIntegral_of_integrableOn (hint_n n)]
  rw [heq_seq] at hereal
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  have hev := eventually_lt_of_lt_liminf
    ((EReal.coe_lt_coe_iff.mpr (by linarith) : ((g 0 - ε / 2 : ℝ) : EReal) < (g 0 : EReal)).trans_le
      hereal)
  have hle_liminf := le_liminf_of_le hbdd_above.isCoboundedUnder_ge
    (hev.mono fun _ hn ↦ (EReal.coe_lt_coe_iff.mp hn).le)
  linarith

/-! ### 5. Reverse-Fatou parametric and radial upper semicontinuity -/

private lemma erealSetIntegral_mul_eq_sub_lintegral {T : Type*} [MeasurableSpace T] {S : Set T}
    {μ : Measure T} {φ : T → ℝ} (hφ_int : IntegrableOn φ S μ)
    (hφ_nn : ∀ᵐ t ∂μ.restrict S, 0 ≤ φ t) {K : ℝ} {f : T → ℝ}
    (hf_meas : AEMeasurable f (μ.restrict S)) (hf_le : ∀ᵐ t ∂μ.restrict S, f t ≤ K) :
    erealSetIntegral (fun t ↦ f t * φ t) S μ =
      ((K * ∫ t in S, φ t ∂μ : ℝ) : EReal) -
        ((∫⁻ t in S, ENNReal.ofReal ((K - f t) * φ t) ∂μ : ℝ≥0∞) : EReal) := by
  let Ppos : ℝ≥0∞ := ∫⁻ t in S, ENNReal.ofReal (f t * φ t) ∂μ
  let Pneg : ℝ≥0∞ := ∫⁻ t in S, ENNReal.ofReal (-(f t * φ t)) ∂μ
  let Kpos : ℝ≥0∞ := ∫⁻ t in S, ENNReal.ofReal (K * φ t) ∂μ
  let Kneg : ℝ≥0∞ := ∫⁻ t in S, ENNReal.ofReal (-(K * φ t)) ∂μ
  let D : ℝ≥0∞ := ∫⁻ t in S, ENNReal.ofReal ((K - f t) * φ t) ∂μ
  have hKφ_int : IntegrableOn (fun t ↦ K * φ t) S μ := hφ_int.const_mul K
  have hKpos_ne : Kpos ≠ ⊤ := ((lintegral_ofReal_le_lintegral_eNorm _).trans_lt hKφ_int.2).ne
  have hKneg_ne : Kneg ≠ ⊤ := ((lintegral_ofReal_le_lintegral_eNorm _).trans_lt hKφ_int.neg.2).ne
  have hPpos_ne : Ppos ≠ ⊤ := ne_top_of_le_ne_top hKpos_ne
    (lintegral_mono_ae ((hf_le.and hφ_nn).mono fun _ ⟨hft, hφt⟩ ↦
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hft hφt)))
  have hpt_id : ∀ᵐ t ∂μ.restrict S,
      ENNReal.ofReal (f t * φ t) + ENNReal.ofReal ((K - f t) * φ t) +
        ENNReal.ofReal (-(K * φ t)) =
        ENNReal.ofReal (K * φ t) + ENNReal.ofReal (-(f t * φ t)) := by
    filter_upwards [hf_le, hφ_nn] with t hft hφt
    have hd_nn : 0 ≤ (K - f t) * φ t := mul_nonneg (sub_nonneg.mpr hft) hφt
    have hf_le_K : f t * φ t ≤ K * φ t := mul_le_mul_of_nonneg_right hft hφt
    have ha : max (f t * φ t) 0 + (K - f t) * φ t + max (-(K * φ t)) 0 =
        max (K * φ t) 0 + max (-(f t * φ t)) 0 := by
      rw [sub_mul]
      rcases le_total (f t * φ t) 0 with h1 | h1 <;> rcases le_total (K * φ t) 0 with h2 | h2
      · rw [max_eq_right h1, max_eq_left (neg_nonneg.mpr h2), max_eq_right h2,
          max_eq_left (neg_nonneg.mpr h1)]; ring
      · rw [max_eq_right h1, max_eq_right (neg_nonpos.mpr h2), max_eq_left h2,
          max_eq_left (neg_nonneg.mpr h1)]; ring
      · rw [max_eq_left h1, max_eq_left (neg_nonneg.mpr h2), max_eq_right h2,
          max_eq_right (neg_nonpos.mpr h1)]; linarith
      · rw [max_eq_left h1, max_eq_right (neg_nonpos.mpr h2), max_eq_left h2,
          max_eq_right (neg_nonpos.mpr h1)]; ring
    have hofReal_max : ∀ r : ℝ, ENNReal.ofReal r = ENNReal.ofReal (max r 0) := fun r ↦ by
      rcases le_total r 0 with hr | hr
      · rw [max_eq_right hr, ENNReal.ofReal_eq_zero.mpr hr, ENNReal.ofReal_zero]
      · rw [max_eq_left hr]
    rw [hofReal_max (f t * φ t), hofReal_max (-(K * φ t)),
      ← ENNReal.ofReal_add (le_max_right _ _) hd_nn,
      ← ENNReal.ofReal_add (add_nonneg (le_max_right _ _) hd_nn) (le_max_right _ _), ha,
      ENNReal.ofReal_add (le_max_right _ _) (le_max_right _ _),
      ← hofReal_max (K * φ t), ← hofReal_max (-(f t * φ t))]
  have hd_meas : AEMeasurable (fun t ↦ (K - f t) * φ t) (μ.restrict S) :=
    (aemeasurable_const.sub hf_meas).mul hφ_int.aemeasurable
  have hsum_enn : Ppos + D + Kneg = Kpos + Pneg := by
    have hm1 : AEMeasurable (fun a ↦ ENNReal.ofReal (-(K * φ a))) (μ.restrict S) :=
      hKφ_int.aemeasurable.neg.ennreal_ofReal
    have hm2 : AEMeasurable (fun a ↦ ENNReal.ofReal ((K - f a) * φ a)) (μ.restrict S) :=
      hd_meas.ennreal_ofReal
    have hm3 : AEMeasurable (fun a ↦ ENNReal.ofReal (-(f a * φ a))) (μ.restrict S) :=
      (hf_meas.mul hφ_int.aemeasurable).neg.ennreal_ofReal
    have hcongr := lintegral_congr_ae hpt_id
    rw [lintegral_add_right' _ hm1, lintegral_add_right' _ hm2,
      lintegral_add_right' _ hm3] at hcongr
    exact hcongr
  have hK_eq : ((K * ∫ t in S, φ t ∂μ : ℝ) : EReal) = (Kpos : EReal) - (Kneg : EReal) := by
    rw [← integral_const_mul, ← erealSetIntegral_of_integrableOn hKφ_int, erealSetIntegral_def]
  rw [erealSetIntegral_def, hK_eq]
  change (Ppos : EReal) - (Pneg : EReal) = ((Kpos : EReal) - (Kneg : EReal)) - (D : EReal)
  rcases eq_or_ne D ⊤ with hD_top | hD_ne
  · have hPneg_top : Pneg = ⊤ := by
      by_contra hPneg_ne
      have h1 : Ppos + D + Kneg ≠ ⊤ := hsum_enn ▸ ENNReal.add_ne_top.mpr ⟨hKpos_ne, hPneg_ne⟩
      simp [hD_top] at h1
    rw [hPneg_top, hD_top, EReal.coe_ennreal_top, EReal.sub_top, EReal.sub_top]
  · have hPneg_ne : Pneg ≠ ⊤ :=
      (ENNReal.add_ne_top.mp (hsum_enn ▸ ENNReal.add_ne_top.mpr
        ⟨ENNReal.add_ne_top.mpr ⟨hPpos_ne, hD_ne⟩, hKneg_ne⟩)).2
    rw [← EReal.coe_ennreal_toReal hPpos_ne, ← EReal.coe_ennreal_toReal hPneg_ne,
      ← EReal.coe_ennreal_toReal hKpos_ne, ← EReal.coe_ennreal_toReal hKneg_ne,
      ← EReal.coe_ennreal_toReal hD_ne, ← EReal.coe_sub, ← EReal.coe_sub, ← EReal.coe_sub,
      EReal.coe_eq_coe_iff]
    have htoReal := congr_arg ENNReal.toReal hsum_enn
    rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hPpos_ne, hD_ne⟩) hKneg_ne,
      ENNReal.toReal_add hPpos_ne hD_ne, ENNReal.toReal_add hKpos_ne hPneg_ne] at htoReal
    linarith

private lemma limsup_coe_sub_coe_ennreal_le {ι : Type*} {l : Filter ι} {d : ι → ℝ≥0∞}
    {d₀ : ℝ≥0∞} (C : ℝ) (hle : d₀ ≤ liminf d l) :
    limsup (fun i ↦ (C : EReal) - (d i : EReal)) l ≤ (C : EReal) - (d₀ : EReal) := by
  have h1 : ∀ a : ℝ≥0∞, a < d₀ → limsup (fun i ↦ (C : EReal) - (d i : EReal)) l ≤
      (C : EReal) - (a : EReal) := fun a ha ↦
    limsup_le_of_le (by isBoundedDefault)
      ((eventually_lt_of_lt_liminf (ha.trans_le hle)).mono fun _ hi ↦
        EReal.sub_le_sub le_rfl (EReal.coe_ennreal_le_coe_ennreal_iff.mpr hi.le))
  rcases eq_or_ne d₀ 0 with rfl | hd₀
  · exact limsup_le_of_le (by isBoundedDefault) (Eventually.of_forall fun _ ↦
      EReal.sub_le_sub le_rfl (EReal.coe_ennreal_le_coe_ennreal_iff.mpr zero_le))
  · rcases eq_top_or_lt_top d₀ with rfl | hd₀_lt
    · rw [EReal.coe_ennreal_top, EReal.sub_top]
      cases hlim : limsup (fun i ↦ (C : EReal) - (d i : EReal)) l with
      | bot => exact le_rfl
      | top =>
        exact False.elim (lt_irrefl ⊤ (hlim ▸ (h1 1 ENNReal.one_lt_top).trans_lt (by
          rw [EReal.coe_ennreal_one, ← EReal.coe_one, ← EReal.coe_sub]; exact EReal.coe_lt_top _)))
      | coe r =>
        exfalso
        let a : ℝ≥0∞ := ENNReal.ofReal (max (C - r + 1) 1)
        have ha_ne : a ≠ ⊤ := ENNReal.ofReal_ne_top
        have hleA := h1 a ha_ne.lt_top
        rw [hlim, ← EReal.coe_ennreal_toReal ha_ne, ENNReal.toReal_ofReal (by positivity),
          ← EReal.coe_sub, EReal.coe_le_coe_iff] at hleA
        linarith [le_max_left (C - r + 1) 1]
    · have hd₀_pos : 0 < d₀.toReal := ENNReal.toReal_pos hd₀ hd₀_lt.ne
      rw [← EReal.coe_ennreal_toReal hd₀_lt.ne, ← EReal.coe_sub]
      refine ereal_le_coe_of_forall_pos_le_add fun ε hε ↦ ?_
      let δ : ℝ := min (ε / 2) (d₀.toReal / 2)
      let a : ℝ≥0∞ := ENNReal.ofReal (d₀.toReal - δ)
      have ha_lt : a < d₀ := by
        rw [← ENNReal.ofReal_toReal hd₀_lt.ne]
        exact (ENNReal.ofReal_lt_ofReal_iff hd₀_pos).mpr
          (by linarith [lt_min (half_pos hε) (half_pos hd₀_pos)])
      have ha_ne : a ≠ ⊤ := ENNReal.ofReal_ne_top
      refine (h1 a ha_lt).trans ?_
      rw [← EReal.coe_ennreal_toReal ha_ne,
        ENNReal.toReal_ofReal (by dsimp [δ]; linarith [min_le_right (ε / 2) (d₀.toReal / 2)]),
        ← EReal.coe_sub, EReal.coe_le_coe_iff]
      dsimp [δ]; linarith [min_le_left (ε / 2) (d₀.toReal / 2)]

/-- Parametric upper semicontinuity via reverse Fatou (extended-real version): if $Y$ is
first-countable, $\varphi \in L^1(\mu|_B)$ is a.e. nonnegative, and $F : Y \to T \to \mathbb{R}$
has $\mu|_B$-a.e. measurable slices bounded above by $K$ on $A \subseteq Y$ and upper
semicontinuous in $y \in A$ for $\mu|_B$-a.e. $t$, then
$y \mapsto \int_B^{\overline{\mathbb{R}}} F(y, t)\varphi(t)\,d\mu(t)$ is upper semicontinuous on
$A$. -/
theorem upperSemicontinuousOn_erealSetIntegral_mul_of_nonneg
    {Y : Type*} [TopologicalSpace Y] [FirstCountableTopology Y] {A : Set Y}
    {T : Type*} [MeasurableSpace T] {B : Set T} {μ : Measure T} {φ : T → ℝ}
    (hφ_int : IntegrableOn φ B μ) (hφ_nn : ∀ᵐ t ∂μ.restrict B, 0 ≤ φ t)
    {K : ℝ} {F : Y → T → ℝ}
    (hF_meas : ∀ y ∈ A, AEMeasurable (F y) (μ.restrict B))
    (hF_le : ∀ y ∈ A, ∀ᵐ t ∂μ.restrict B, F y t ≤ K)
    (hF_usc : ∀ᵐ t ∂μ.restrict B, UpperSemicontinuousOn (fun y ↦ F y t) A) :
    UpperSemicontinuousOn
      (fun y ↦ erealSetIntegral (fun t ↦ F y t * φ t) B μ) A := by
  rw [upperSemicontinuousOn_iff_limsup_le]; intro y₀ hy₀
  by_cases hne : (𝓝[A] y₀).NeBot
  · obtain ⟨ys, hys_lim, hys_nhds⟩ :=
      @exists_seq_tendsto_limsup EReal Y _ _ _ _ (𝓝[A] y₀) hne _
        (fun y ↦ erealSetIntegral (fun t ↦ F y t * φ t) B μ)
        (by isBoundedDefault) (by isBoundedDefault)
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hys_nhds.eventually self_mem_nhdsWithin)
    let zs : ℕ → Y := fun n ↦ ys (n + N₀)
    have hzs_mem : ∀ n : ℕ, zs n ∈ A := fun n ↦ hN₀ (n + N₀) (Nat.le_add_left N₀ n)
    have hzs_nhds : Tendsto zs atTop (𝓝[A] y₀) := hys_nhds.comp (tendsto_add_atTop_nat N₀)
    have hzs_lim : Tendsto
        (fun n : ℕ ↦ erealSetIntegral (fun t ↦ F (zs n) t * φ t) B μ) atTop
        (𝓝 (limsup (fun y ↦ erealSetIntegral (fun t ↦ F y t * φ t) B μ) (𝓝[A] y₀))) :=
      hys_lim.comp (tendsto_add_atTop_nat N₀)
    let C : ℝ := K * ∫ t in B, φ t ∂μ
    let d : Y → ℝ≥0∞ := fun y ↦ ∫⁻ t in B, ENNReal.ofReal ((K - F y t) * φ t) ∂μ
    have hrep_y₀ : erealSetIntegral (fun t ↦ F y₀ t * φ t) B μ = (C : EReal) - (d y₀ : EReal) :=
      erealSetIntegral_mul_eq_sub_lintegral hφ_int hφ_nn (hF_meas y₀ hy₀) (hF_le y₀ hy₀)
    have hrep_zs : ∀ n : ℕ,
        erealSetIntegral (fun t ↦ F (zs n) t * φ t) B μ = (C : EReal) - (d (zs n) : EReal) :=
      fun n ↦ erealSetIntegral_mul_eq_sub_lintegral hφ_int hφ_nn
        (hF_meas (zs n) (hzs_mem n)) (hF_le (zs n) (hzs_mem n))
    have hd_meas : ∀ n : ℕ,
        AEMeasurable (fun t ↦ ENNReal.ofReal ((K - F (zs n) t) * φ t)) (μ.restrict B) :=
      fun n ↦ ((aemeasurable_const.sub (hF_meas (zs n) (hzs_mem n))).mul
        hφ_int.aemeasurable).ennreal_ofReal
    have hpt_fatou : ∀ᵐ t ∂μ.restrict B,
        ENNReal.ofReal ((K - F y₀ t) * φ t) ≤
          liminf (fun n : ℕ ↦ ENNReal.ofReal ((K - F (zs n) t) * φ t)) atTop := by
      filter_upwards [hφ_nn, hF_usc] with t hφt husc_t
      rcases eq_or_lt_of_le hφt with hφ0 | hφ_pos
      · simp [← hφ0]
      · by_cases hzero : (K - F y₀ t) * φ t ≤ 0
        · simp [ENNReal.ofReal_eq_zero.mpr hzero]
        · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
          have hev_nhds : {y : Y | F y t < F y₀ t + (ε : ℝ) / φ t} ∈ 𝓝[A] y₀ :=
            husc_t y₀ hy₀ (F y₀ t + (ε : ℝ) / φ t)
              (by linarith [div_pos (show (0 : ℝ) < ε by exact_mod_cast hε) hφ_pos])
          have hev_n : ∀ᶠ n : ℕ in atTop,
              ENNReal.ofReal ((K - F y₀ t) * φ t) - (ε : ℝ≥0∞) ≤
                ENNReal.ofReal ((K - F (zs n) t) * φ t) := by
            filter_upwards [hzs_nhds.eventually hev_nhds] with n hn_lt
            have hstep : (K - F y₀ t) * φ t - (ε : ℝ) ≤ (K - F (zs n) t) * φ t := by
              have h1 : (F (zs n) t - F y₀ t) * φ t < (ε : ℝ) :=
                (lt_div_iff₀ hφ_pos).mp (by change F (zs n) t < _ at hn_lt; linarith)
              linarith
            calc
              ENNReal.ofReal ((K - F y₀ t) * φ t) - (ε : ℝ≥0∞)
                = ENNReal.ofReal ((K - F y₀ t) * φ t) - ENNReal.ofReal (ε : ℝ) := by
                  rw [ENNReal.ofReal_coe_nnreal]
              _ ≤ ENNReal.ofReal ((K - F y₀ t) * φ t - (ε : ℝ)) :=
                  (ENNReal.ofReal_sub _ (NNReal.coe_nonneg ε)).symm.le
              _ ≤ ENNReal.ofReal ((K - F (zs n) t) * φ t) := ENNReal.ofReal_le_ofReal hstep
          exact tsub_le_iff_right.mp (le_liminf_of_le (by isBoundedDefault) hev_n)
    have hlimsup_zs := limsup_coe_sub_coe_ennreal_le C
      ((lintegral_mono_ae hpt_fatou).trans (lintegral_liminf_le' hd_meas))
    have hfn : (fun i ↦ (C : EReal) - (d (zs i) : EReal)) =
        fun i ↦ erealSetIntegral (fun t ↦ F (zs i) t * φ t) B μ :=
      funext fun i ↦ (hrep_zs i).symm
    rw [hfn, hzs_lim.limsup_eq, ← hrep_y₀] at hlimsup_zs
    exact hlimsup_zs
  · rw [not_neBot] at hne; simp [hne]

/-- Parametric upper semicontinuity via reverse Fatou (real Bochner version): when each weighted
slice $t \mapsto F(y, t)\varphi(t)$ is Bochner integrable on $B$ for $y \in A$,
$y \mapsto \int_B F(y, t)\varphi(t)\,d\mu(t)$ is upper semicontinuous on $A$. -/
theorem upperSemicontinuousOn_integral_mul_of_nonneg
    {Y : Type*} [TopologicalSpace Y] [FirstCountableTopology Y] {A : Set Y}
    {T : Type*} [MeasurableSpace T] {B : Set T} {μ : Measure T} {φ : T → ℝ}
    (hφ_int : IntegrableOn φ B μ) (hφ_nn : ∀ᵐ t ∂μ.restrict B, 0 ≤ φ t)
    {K : ℝ} {F : Y → T → ℝ}
    (hF_int : ∀ y ∈ A, IntegrableOn (fun t ↦ F y t * φ t) B μ)
    (hF_meas : ∀ y ∈ A, AEMeasurable (F y) (μ.restrict B))
    (hF_le : ∀ y ∈ A, ∀ᵐ t ∂μ.restrict B, F y t ≤ K)
    (hF_usc : ∀ᵐ t ∂μ.restrict B, UpperSemicontinuousOn (fun y ↦ F y t) A) :
    UpperSemicontinuousOn (fun y ↦ ∫ t in B, F y t * φ t ∂μ) A := by
  have husc_ereal := upperSemicontinuousOn_erealSetIntegral_mul_of_nonneg hφ_int hφ_nn
    hF_meas hF_le hF_usc
  intro y₀ hy₀ r hr
  have hr_ereal : erealSetIntegral (fun t ↦ F y₀ t * φ t) B μ < (r : EReal) := by
    rwa [erealSetIntegral_of_integrableOn (hF_int y₀ hy₀), EReal.coe_lt_coe_iff]
  filter_upwards [husc_ereal y₀ hy₀ (r : EReal) hr_ereal, self_mem_nhdsWithin] with y hy_lt hyA
  have hy_lt' : erealSetIntegral (fun t ↦ F y t * φ t) B μ < (r : EReal) := hy_lt
  rwa [erealSetIntegral_of_integrableOn (hF_int y hyA), EReal.coe_lt_coe_iff] at hy_lt'

/-- Radial upper-semicontinuity preservation along rays on $[0, 1]$ (extended-real version): if
$E$ is a real module, $\varphi \in L^1(0, 1)$ is a.e. nonnegative on $(0, 1)$, and
$s \mapsto \beta(s \cdot u)$ is upper semicontinuous on $[0, 1]$, then
$s \mapsto \int_{(0, 1)}^{\overline{\mathbb{R}}} \beta(t \cdot (s \cdot u)) \varphi(t)\,dt$ is
upper semicontinuous on $[0, 1]$. -/
theorem upperSemicontinuousOn_radial_erealSetIntegral_Ioo
    {E : Type*} [AddCommMonoid E] [Module ℝ E] {φ : ℝ → ℝ}
    (hφ_int : IntegrableOn φ (Ioo 0 1) volume)
    (hφ_nn : ∀ᵐ t ∂volume.restrict (Ioo 0 1), 0 ≤ φ t)
    {β : E → ℝ} {u : E} (hβ_usc : UpperSemicontinuousOn (fun s : ℝ ↦ β (s • u)) (Icc 0 1)) :
    UpperSemicontinuousOn
      (fun s : ℝ ↦ erealSetIntegral (fun t ↦ β (t • (s • u)) * φ t) (Ioo 0 1) volume)
      (Icc 0 1) := by
  obtain ⟨K, hK⟩ := hβ_usc.bddAbove_of_isCompact isCompact_Icc
  have hray_meas : Measurable ((Icc (0 : ℝ) 1).domRestrict fun τ : ℝ ↦ β (τ • u)) :=
    (upperSemicontinuousOn_iff_restrict.mpr hβ_usc).measurable
  have hts_mem : ∀ {t s : ℝ}, t ∈ Ioo (0 : ℝ) 1 → s ∈ Icc (0 : ℝ) 1 → t * s ∈ Icc (0 : ℝ) 1 :=
    fun ht hs ↦ ⟨mul_nonneg ht.1.le hs.1, by nlinarith [ht.1, ht.2, hs.1, hs.2]⟩
  have hF_meas : ∀ s ∈ Icc (0 : ℝ) 1,
      AEMeasurable (fun t : ℝ ↦ β (t • (s • u))) (volume.restrict (Ioo 0 1)) := fun s hs ↦ by
    have hcomp := hray_meas.comp ((measurable_subtype_coe.mul_const s).subtype_mk :
      Measurable fun t : Ioo (0 : ℝ) 1 ↦ (⟨(t : ℝ) * s, hts_mem t.2 hs⟩ : Icc (0 : ℝ) 1))
    rw [show ((Icc (0 : ℝ) 1).domRestrict (fun τ : ℝ ↦ β (τ • u)) ∘
        fun t : Ioo (0 : ℝ) 1 ↦ (⟨(t : ℝ) * s, hts_mem t.2 hs⟩ : Icc (0 : ℝ) 1)) =
        (Ioo (0 : ℝ) 1).domRestrict fun t : ℝ ↦ β (t • (s • u)) by
      ext ⟨t, _⟩; simp [Set.domRestrict, mul_smul]] at hcomp
    exact aemeasurable_restrict_of_measurable_subtype measurableSet_Ioo hcomp
  have hF_le : ∀ s ∈ Icc (0 : ℝ) 1, ∀ᵐ (t : ℝ) ∂volume.restrict (Ioo 0 1), β (t • (s • u)) ≤ K :=
    fun s hs ↦ (ae_restrict_mem (measurableSet_Ioo : MeasurableSet (Ioo (0 : ℝ) 1))).mono
      fun t ht ↦ by rw [smul_smul]; exact hK ⟨t * s, hts_mem ht hs, rfl⟩
  have hF_usc : ∀ᵐ (t : ℝ) ∂volume.restrict (Ioo 0 1),
      UpperSemicontinuousOn (fun s : ℝ ↦ β (t • (s • u))) (Icc 0 1) :=
    (ae_restrict_mem (measurableSet_Ioo : MeasurableSet (Ioo (0 : ℝ) 1))).mono fun t ht ↦ by
      simpa only [Function.comp_def, Pi.mul_apply, id_eq, mul_smul] using
        hβ_usc.comp (continuous_const.mul continuous_id).continuousOn fun _ hs ↦ hts_mem ht hs
  exact upperSemicontinuousOn_erealSetIntegral_mul_of_nonneg hφ_int hφ_nn hF_meas hF_le hF_usc

/-- Radial upper-semicontinuity preservation along rays on $[0, 1]$ (real Bochner version). -/
theorem upperSemicontinuousOn_radial_integral_Ioo
    {E : Type*} [AddCommMonoid E] [Module ℝ E] {φ : ℝ → ℝ}
    (hφ_int : IntegrableOn φ (Ioo 0 1) volume)
    (hφ_nn : ∀ᵐ t ∂volume.restrict (Ioo 0 1), 0 ≤ φ t)
    {β : E → ℝ} {u : E} (hβ_usc : UpperSemicontinuousOn (fun s : ℝ ↦ β (s • u)) (Icc 0 1))
    (hβ_int : ∀ s ∈ Icc (0 : ℝ) 1,
      IntegrableOn (fun t : ℝ ↦ β (t • (s • u)) * φ t) (Ioo 0 1) volume) :
    UpperSemicontinuousOn
      (fun s : ℝ ↦ ∫ t in Ioo (0 : ℝ) 1, β (t • (s • u)) * φ t) (Icc 0 1) := by
  have husc_ereal := upperSemicontinuousOn_radial_erealSetIntegral_Ioo hφ_int hφ_nn hβ_usc
  intro s₀ hs₀ r hr
  have hr_ereal :
      erealSetIntegral (fun t ↦ β (t • (s₀ • u)) * φ t) (Ioo 0 1) volume < (r : EReal) := by
    rwa [erealSetIntegral_of_integrableOn (hβ_int s₀ hs₀), EReal.coe_lt_coe_iff]
  filter_upwards [husc_ereal s₀ hs₀ (r : EReal) hr_ereal, self_mem_nhdsWithin] with s hs_lt hs_mem
  have hs_lt' : erealSetIntegral (fun t ↦ β (t • (s • u)) * φ t) (Ioo 0 1) volume < (r : EReal) :=
    hs_lt
  rwa [erealSetIntegral_of_integrableOn (hβ_int s hs_mem), EReal.coe_lt_coe_iff] at hs_lt'

end ERealSetIntegralAndApprox

end MeasureTheory
