module

public import PaperLib.Geometry.SubRiemannian.SubRiemannianCalibration

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Quantitative Outward Minimality for Class `ℬ` and Korányi Balls in `ℍ¹`

Quantitative outward minimality and global outward-minimizing properties for domains in the
horizontal calibration class `ℬ` (`IsClassB`), together with explicit membership and outward
minimality of Korányi balls (`δ = 0`, `H₀ = 3 / R`) in `ℍ¹`:

1. **Parabolic dilation containment scale and quantitative outward minimality (`IsClassB`)**:
   - `dilationSup B G = sInf {ENNReal.ofReal l | 0 < l ∧ G ⊆ δ_l(B)} ∈ [0, ∞]`
     (with `sInf ∅ = ⊤`).
   - Quantitative superset inequality: for `B ∈ ℬ` and `B ⊆ F ∈ 𝒫_ℍ`,
     `P_ℍ(B) + (δ / dilationSup B F) * |F \ B| ≤ P_ℍ(F)`.
   - Quantitative general intersection inequality: for `G ∈ 𝒫_ℍ` and `μ > 0`,
     `P_ℍ(G ∩ δ_μ(B)) + (δ / max (dilationSup B G) μ) * |G \ δ_μ(B)| ≤ P_ℍ(G)`
     (and its `μ = 1` specialization).
   - `IsClassB.isOutwardMinimizing`, `IsClassB.isOutwardMinimizing_symmDilation`, and left
     translation preservation `IsOutwardMinimizing.image_symmLeftMul`.
2. **Korányi balls in class `ℬ`**:
   - `isClassB_koranyiBall`: `IsClassB (koranyiBall R) 0 (3 / R)` for `R > 0`, plus
     `isCaccioppoliSet_koranyiBall`, `isOutwardMinimizing_koranyiBall`, and
     `isOutwardMinimizing_symmLeftMul_koranyiBall`.

## Main declarations

- `Heisenberg.dilationSup`, `Heisenberg.dilationSup_def`, `Heisenberg.dilationSup_empty`,
  `Heisenberg.dilationSup_le_of_subset`, `Heisenberg.dilationSup_mono`,
  `Heisenberg.one_le_dilationSup_of_subset`, `Heisenberg.dilationSup_symmDilation`,
  `Heisenberg.dilationSup_union_self`.
- `Heisenberg.IsClassB.horizPerim_ge_add_volume_sdiff`,
  `Heisenberg.IsClassB.horizPerim_ge_inter_add_volume_sdiff`,
  `Heisenberg.IsClassB.horizPerim_ge_inter_add_volume_sdiff_one`,
  `Heisenberg.IsClassB.horizPerim_toReal_ge_inter_add_volume_sdiff`,
  `Heisenberg.IsClassB.isOutwardMinimizing`,
  `Heisenberg.IsClassB.isOutwardMinimizing_symmDilation`,
  `Heisenberg.IsOutwardMinimizing.image_symmLeftMul`.
- `Heisenberg.isClassB_koranyiBall`, `Heisenberg.isCaccioppoliSet_koranyiBall`,
  `Heisenberg.isOutwardMinimizing_koranyiBall`,
  `Heisenberg.isOutwardMinimizing_symmLeftMul_koranyiBall`.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ContDiff ENNReal Real

noncomputable section

namespace Heisenberg

/-! ### 1. Parabolic Dilation Containment Scale and Quantitative Outward Minimality -/

section QuantitativeOutwardMinimality

private lemma ae_offZAxis : ∀ᵐ p : ℝ × ℝ × ℝ ∂volume, p.1 ^ 2 + p.2.1 ^ 2 ≠ 0 := by
  have hx : ∀ᵐ p : ℝ × ℝ × ℝ ∂volume, p.1 ≠ 0 := by
    rw [ae_iff, show {a : ℝ × ℝ × ℝ | ¬ a.1 ≠ 0} =
      ({0} : Set ℝ) ×ˢ (univ : Set (ℝ × ℝ)) by ext ⟨x, y, z⟩; simp,
      Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]
  exact hx.mono fun p hp h0 ↦ hp (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg p.2.1]))

private lemma symmDilation_inv_cancel {r : ℝ} (hr : r ≠ 0) (p : ℝ × ℝ × ℝ) :
    symmDilation r (symmDilation r⁻¹ p) = p := by
  rw [symmDilation_symmDilation, mul_inv_cancel₀ hr, symmDilation_one]

private lemma inv_symmDilation_cancel {r : ℝ} (hr : r ≠ 0) (p : ℝ × ℝ × ℝ) :
    symmDilation r⁻¹ (symmDilation r p) = p := by
  rw [symmDilation_symmDilation, inv_mul_cancel₀ hr, symmDilation_one]

private lemma image_symmDilation_image {a b : ℝ} (B : Set (ℝ × ℝ × ℝ)) :
    symmDilation a '' (symmDilation b '' B) = symmDilation (a * b) '' B := by
  rw [← image_comp]; congr 1; funext p; exact symmDilation_symmDilation a b p

/-- Minimal parabolic dilation scale `λ_G = inf {l > 0 | G ⊆ δ_l(B)} ∈ [0, ∞]` needed for
`δ_l(B)` to contain `G` (taking the value `⊤` when no positive dilation of `B` contains `G`). -/
def dilationSup (B G : Set (ℝ × ℝ × ℝ)) : ℝ≥0∞ :=
  sInf {x : ℝ≥0∞ | ∃ l : ℝ, 0 < l ∧ G ⊆ symmDilation l '' B ∧ x = ENNReal.ofReal l}

lemma dilationSup_def (B G : Set (ℝ × ℝ × ℝ)) :
    dilationSup B G =
      sInf {x : ℝ≥0∞ |
        ∃ l : ℝ, 0 < l ∧ G ⊆ symmDilation l '' B ∧ x = ENNReal.ofReal l} := rfl

@[simp, grind =] lemma dilationSup_empty (B : Set (ℝ × ℝ × ℝ)) : dilationSup B ∅ = 0 := by
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) bot_le
  rcases lt_or_ge ε ⊤ with hεt | hεt
  · have hpos : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hεt.ne
    have hle : dilationSup B ∅ ≤ ENNReal.ofReal ε.toReal :=
      sInf_le ⟨ε.toReal, hpos, empty_subset _, rfl⟩
    rw [ENNReal.ofReal_toReal hεt.ne] at hle
    exact hle.trans (by simp)
  · simp [top_unique hεt]

/-- If `G ⊆ symmDilation l '' B` for `l > 0`, then `dilationSup B G ≤ ENNReal.ofReal l`. -/
theorem dilationSup_le_of_subset {B G : Set (ℝ × ℝ × ℝ)} {l : ℝ} (hl : 0 < l)
    (hsub : G ⊆ symmDilation l '' B) : dilationSup B G ≤ ENNReal.ofReal l :=
  sInf_le ⟨l, hl, hsub, rfl⟩

/-- Monotonicity of `dilationSup B` with respect to set inclusion in the second argument. -/
theorem dilationSup_mono {B G₁ G₂ : Set (ℝ × ℝ × ℝ)} (h : G₁ ⊆ G₂) :
    dilationSup B G₁ ≤ dilationSup B G₂ :=
  sInf_le_sInf fun _ ⟨l, hl, hsub, hx⟩ ↦ ⟨l, hl, h.trans hsub, hx⟩

/-- If `0 < volume B < ⊤` and `B ⊆ G`, then `1 ≤ dilationSup B G`. -/
theorem one_le_dilationSup_of_subset {B G : Set (ℝ × ℝ × ℝ)} (hpos : 0 < volume B)
    (hfin : volume B < ⊤) (hBG : B ⊆ G) : 1 ≤ dilationSup B G := by
  refine le_sInf ?_
  rintro _ ⟨l, hl, hsub, rfl⟩
  have hle : 1 ≤ l := by
    by_contra hlt; push Not at hlt
    have hv : volume B ≤ volume (symmDilation l '' B) := measure_mono (hBG.trans hsub)
    rw [volume_image_symmDilation, abs_of_pos hl] at hv
    have hv_real := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin.ne) hv
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at hv_real
    have hvol_pos : 0 < (volume B).toReal := ENNReal.toReal_pos hpos.ne' hfin.ne
    nlinarith [pow_lt_one₀ hl.le hlt (by norm_num : 4 ≠ 0)]
  exact ENNReal.one_le_ofReal.mpr hle

/-- Scaling of `dilationSup` in the base set:
`dilationSup (symmDilation μ '' B) G = dilationSup B G / ENNReal.ofReal μ` for `μ > 0`. -/
theorem dilationSup_symmDilation {B G : Set (ℝ × ℝ × ℝ)} {μ : ℝ} (hμ : 0 < μ) :
    dilationSup (symmDilation μ '' B) G = dilationSup B G / ENNReal.ofReal μ := by
  have hμ_ne0 : ENNReal.ofReal μ ≠ 0 := (ENNReal.ofReal_pos.mpr hμ).ne'
  have hμ_top : ENNReal.ofReal μ ≠ ⊤ := ENNReal.ofReal_ne_top
  refine le_antisymm ?_ ?_
  · rw [ENNReal.le_div_iff_mul_le (Or.inl hμ_ne0) (Or.inl hμ_top)]
    refine le_sInf ?_
    rintro _ ⟨r, hr, hsub, rfl⟩
    have hsub' : G ⊆ symmDilation (r / μ) '' (symmDilation μ '' B) := by
      rwa [image_symmDilation_image, div_mul_cancel₀ _ hμ.ne']
    have hle := dilationSup_le_of_subset (div_pos hr hμ) hsub'
    have hm : dilationSup (symmDilation μ '' B) G * ENNReal.ofReal μ ≤
        ENNReal.ofReal (r / μ) * ENNReal.ofReal μ := by gcongr
    rwa [← ENNReal.ofReal_mul (div_nonneg hr.le hμ.le), div_mul_cancel₀ _ hμ.ne'] at hm
  · rw [ENNReal.div_le_iff hμ_ne0 hμ_top, ← ENNReal.div_le_iff_le_mul (Or.inl hμ_ne0)
      (Or.inl hμ_top)]
    refine le_sInf ?_
    rintro _ ⟨l, hl, hsub, rfl⟩
    rw [image_symmDilation_image] at hsub
    rw [ENNReal.div_le_iff hμ_ne0 hμ_top, ← ENNReal.ofReal_mul hl.le]
    exact dilationSup_le_of_subset (mul_pos hl hμ) hsub

/-- For a strictly parabolic starshaped set `B` (`0 < volume B < ⊤`),
`dilationSup B (G ∪ B) = max (dilationSup B G) 1`. -/
theorem dilationSup_union_self {B G : Set (ℝ × ℝ × ℝ)} {F : ℝ × ℝ × ℝ → ℝ}
    (hSt : IsStrictlyParabolicStarshaped B F) (hpos : 0 < volume B) (hfin : volume B < ⊤) :
    dilationSup B (G ∪ B) = max (dilationSup B G) 1 := by
  refine le_antisymm ?_ (max_le (dilationSup_mono subset_union_left)
    (one_le_dilationSup_of_subset hpos hfin subset_union_right))
  have hB_sub : ∀ r : ℝ, 1 ≤ r → B ⊆ symmDilation r '' B := fun r hr p hp ↦ by
    rcases eq_or_lt_of_le hr with rfl | hgt
    · exact ⟨p, hp, symmDilation_one p⟩
    · have hr0 : 0 < r := zero_lt_one.trans hgt
      have hsg : starGauge B p < 1 := by
        have hm : p ∈ (fun q : ℝ × ℝ × ℝ ↦ (1 * q.1, 1 * q.2.1, 1 ^ 2 * q.2.2)) '' B :=
          ⟨p, hp, by simp⟩
        exact (mem_dilation_iff_starGauge_lt hSt zero_lt_one).mp hm
      have hm' := (mem_dilation_iff_starGauge_lt hSt hr0).mpr (hsg.trans hgt)
      simpa [symmDilation_def] using hm'
  rcases eq_top_or_lt_top (dilationSup B G) with htop | hlt
  · simp [htop]
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rcases lt_or_ge ε ⊤ with hεt | hεt
    · have hlt' : dilationSup B G < max (dilationSup B G) 1 + ε :=
        (le_max_left _ _).trans_lt (ENNReal.lt_add_right
          (max_lt hlt ENNReal.one_lt_top).ne hε.ne')
      obtain ⟨_, ⟨l, hl, hsubG, rfl⟩, hl_lt⟩ := sInf_lt_iff.mp hlt'
      let r : ℝ := max l 1
      have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one (le_max_right l 1)
      have hG_sub : G ⊆ symmDilation r '' B := hsubG.trans fun p hp ↦ by
        rcases eq_or_lt_of_le (le_max_left l 1) with heq | hlr
        · change p ∈ symmDilation (max l 1) '' B; rwa [← heq]
        · have hp_sg : starGauge B p < l :=
            (mem_dilation_iff_starGauge_lt hSt hl).mp (by simpa [symmDilation_def] using hp)
          simpa [symmDilation_def] using
            (mem_dilation_iff_starGauge_lt hSt hr_pos).mpr (hp_sg.trans hlr)
      have hub : dilationSup B (G ∪ B) ≤ ENNReal.ofReal r :=
        dilationSup_le_of_subset hr_pos (union_subset hG_sub (hB_sub r (le_max_right l 1)))
      have hr_le : ENNReal.ofReal r ≤ max (dilationSup B G) 1 + ε := by
        dsimp [r]
        rcases le_total l 1 with h1 | h1
        · rw [max_eq_right h1, ENNReal.ofReal_one]
          exact (le_max_right _ _).trans le_self_add
        · rw [max_eq_left h1]; exact hl_lt.le
      exact hub.trans hr_le
    · simp [top_unique hεt]

private lemma volume_pos_of_isClassB {B : Set (ℝ × ℝ × ℝ)} {δ H₀ : ℝ}
    (hB : IsClassB B δ H₀) : 0 < volume B := by
  rcases hB with ⟨_, _, R₀, f, _, hR₀, rfl, hfc, hfp, _⟩
  have hopen := isOpen_axialDomain hR₀ hfc
  exact hopen.measure_pos volume ⟨0, by simp [mem_axialDomain_iff, sq_pos_of_pos hR₀,
    hfp 0 ⟨le_rfl, hR₀⟩]⟩

/-- **Quantitative outward minimality (superset form)**: if `B ∈ ℬ` has lower horizontal mean
curvature bound `δ ≥ 0`, then every `ℍ`-Caccioppoli superset `F ⊇ B` satisfies
`P_ℍ(B) + (ENNReal.ofReal δ / dilationSup B F) * |F \ B| ≤ P_ℍ(F)`. -/
theorem IsClassB.horizPerim_ge_add_volume_sdiff {B F : Set (ℝ × ℝ × ℝ)} {δ H₀ : ℝ}
    (hB : IsClassB B δ H₀) (hF : IsCaccioppoliSet F) (hBF : B ⊆ F) :
    horizPerim B univ + ENNReal.ofReal δ / dilationSup B F * volume (F \ B) ≤
      horizPerim F univ := by
  have hB_cacc := hB.isCaccioppoliSet
  have hB_Copy := hB
  rcases hB with ⟨hδ0, _, _, _, Φ, _, _, _, _, _, _, _, hSt, hΦ2, hcurv⟩
  have hgrad : ∀ p ∈ frontier B, p.1 ^ 2 + p.2.1 ^ 2 ≠ 0 → horizGrad Φ p ≠ 0 :=
    fun p hp hne ↦ (hcurv p hp hne).1
  let U := calibField B Φ
  have hU_cd := contDiffOn_calibField hSt hΦ2 hgrad
  have hU_norm : ∀ p, p.1 ^ 2 + p.2.1 ^ 2 ≠ 0 → horizNorm (U p) ≤ 1 :=
    fun p hp ↦ (horizNorm_calibField hSt hgrad hp).le
  have hU_div : ∀ p, p.1 ^ 2 + p.2.1 ^ 2 ≠ 0 → 0 ≤ horizDiv U p :=
    fun p hp ↦ (div_nonneg hδ0 (starGauge_nonneg hSt p)).trans
      (horizDiv_calibField_bounds hSt hΦ2 hcurv hp).1
  have hcal_F : ∫⁻ p in F, ENNReal.ofReal (horizDiv U p) ∂volume ≤ horizPerim F univ :=
    lintegral_horizDiv_le_horizPerim hU_cd hU_norm hU_div hF.1 hF.2.1
  have hsat_B : horizPerim B univ = ∫⁻ p in B, ENNReal.ofReal (horizDiv U p) ∂volume := by
    have h1 := horizPerim_symmDilation_eq_lintegral_horizDiv_calibField hB_Copy hSt hΦ2 hcurv
      zero_lt_one
    have himg : Heisenberg.symmDilation 1 '' B = B := by ext p; simp
    rwa [himg] at h1
  have hB_open : IsOpen B := by
    rw [hSt.2.2.2.1]; exact isOpen_lt hSt.1.continuous continuous_const
  have hFB_nm : NullMeasurableSet (F \ B) volume :=
    hF.1.diff hB_open.measurableSet.nullMeasurableSet
  have hsplit : ∫⁻ p in F, ENNReal.ofReal (horizDiv U p) ∂volume =
      (∫⁻ p in B, ENNReal.ofReal (horizDiv U p) ∂volume) +
      (∫⁻ p in F \ B, ENNReal.ofReal (horizDiv U p) ∂volume) := by
    have hunion : B ∪ (F \ B) = F := union_sdiff_cancel hBF
    nth_rw 1 [← hunion]
    rw [Measure.restrict_union₀ (Disjoint.aedisjoint disjoint_sdiff_self_right) hFB_nm,
      lintegral_add_measure]
  suffices hrem : ENNReal.ofReal δ / dilationSup B F * volume (F \ B) ≤
      ∫⁻ p in F \ B, ENNReal.ofReal (horizDiv U p) ∂volume by
    calc horizPerim B univ + ENNReal.ofReal δ / dilationSup B F * volume (F \ B)
        ≤ (∫⁻ p in B, ENNReal.ofReal (horizDiv U p) ∂volume) +
          (∫⁻ p in F \ B, ENNReal.ofReal (horizDiv U p) ∂volume) := by
          rw [← hsat_B]; exact add_le_add_right hrem _
      _ = ∫⁻ p in F, ENNReal.ofReal (horizDiv U p) ∂volume := hsplit.symm
      _ ≤ horizPerim F univ := hcal_F
  rcases eq_top_or_lt_top (dilationSup B F) with htop | hlt
  · simp [htop]
  · have hge1 : 1 ≤ dilationSup B F :=
      one_le_dilationSup_of_subset (volume_pos_of_isClassB hB_Copy) hB_cacc.2.1 hBF
    have hpos_sup : 0 < dilationSup B F := zero_lt_one.trans_le hge1
    obtain ⟨M, hM_sub, hM_meas, hM_ae⟩ := hFB_nm.exists_measurable_subset_ae_eq
    have hfor_l : ∀ l : ℝ, 0 < l → F ⊆ Heisenberg.symmDilation l '' B →
        ENNReal.ofReal δ / ENNReal.ofReal l * volume (F \ B) ≤
          ∫⁻ p in F \ B, ENNReal.ofReal (horizDiv U p) ∂volume := fun l hl hsub ↦ by
      rw [← ENNReal.ofReal_div_of_pos hl, ← setLIntegral_const (F \ B),
        Measure.restrict_congr_set hM_ae.symm]
      refine lintegral_mono_ae ?_
      filter_upwards [ae_restrict_of_ae ae_offZAxis, ae_restrict_mem hM_meas] with p hp_ne hp_M
      have hp_mem : p ∈ F \ B := hM_sub hp_M
      refine ENNReal.ofReal_le_ofReal ?_
      have hsg_lt : starGauge B p < l :=
        (mem_dilation_iff_starGauge_lt hSt hl).mp (by simpa [symmDilation_def] using hsub hp_mem.1)
      have hsg_pos : 0 < starGauge B p :=
        starGauge_pos_of_ne_zero hSt (fun h0 ↦ hp_ne (by simp [h0]))
      exact (div_le_div_of_nonneg_left hδ0 hsg_pos hsg_lt.le).trans
        (horizDiv_calibField_bounds hSt hΦ2 hcurv hp_ne).1
    let s₀ : ℝ := (dilationSup B F).toReal
    have hs₀_pos : 0 < s₀ := ENNReal.toReal_pos hpos_sup.ne' hlt.ne
    have hs₀_eq : ENNReal.ofReal s₀ = dilationSup B F := ENNReal.ofReal_toReal hlt.ne
    have hfor_r : ∀ r : ℝ, s₀ < r →
        ENNReal.ofReal δ / ENNReal.ofReal r * volume (F \ B) ≤
          ∫⁻ p in F \ B, ENNReal.ofReal (horizDiv U p) ∂volume := fun r hr ↦ by
      have hlt_r : dilationSup B F < ENNReal.ofReal r := by
        rw [← hs₀_eq]; exact (ENNReal.ofReal_lt_ofReal_iff (hs₀_pos.trans hr)).mpr hr
      obtain ⟨_, ⟨l, hl, hsub, rfl⟩, hl_r⟩ := sInf_lt_iff.mp hlt_r
      have hdiv_le :
          ENNReal.ofReal δ / ENNReal.ofReal r ≤ ENNReal.ofReal δ / ENNReal.ofReal l :=
        ENNReal.div_le_div_left hl_r.le _
      have hmul_le : ENNReal.ofReal δ / ENNReal.ofReal r * volume (F \ B) ≤
          ENNReal.ofReal δ / ENNReal.ofReal l * volume (F \ B) := by gcongr
      exact hmul_le.trans (hfor_l l hl hsub)
    have hvol_fin : volume (F \ B) ≠ ⊤ := ((measure_mono sdiff_subset).trans_lt hF.2.1).ne
    have hlim : Tendsto (fun n : ℕ ↦
        ENNReal.ofReal δ / ENNReal.ofReal (s₀ + 1 / ((n : ℝ) + 1)) * volume (F \ B))
        atTop (𝓝 (ENNReal.ofReal δ / dilationSup B F * volume (F \ B))) := by
      have ht_r : Tendsto (fun n : ℕ ↦ s₀ + 1 / ((n : ℝ) + 1)) atTop (𝓝 s₀) := by
        simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      have ht_of : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (s₀ + 1 / ((n : ℝ) + 1)))
          atTop (𝓝 (dilationSup B F)) := by
        rw [← hs₀_eq]; exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp ht_r
      have ht_div : Tendsto (fun n : ℕ ↦
          ENNReal.ofReal δ / ENNReal.ofReal (s₀ + 1 / ((n : ℝ) + 1)))
          atTop (𝓝 (ENNReal.ofReal δ / dilationSup B F)) :=
        ENNReal.Tendsto.div tendsto_const_nhds (Or.inr hpos_sup.ne') ht_of (Or.inl hlt.ne)
      exact ENNReal.Tendsto.mul_const ht_div (Or.inr hvol_fin)
    exact le_of_tendsto hlim (Eventually.of_forall fun n ↦
      hfor_r (s₀ + 1 / ((n : ℝ) + 1)) (lt_add_of_pos_right s₀ (by positivity)))

/-- Every domain `B` in the horizontal calibration class `ℬ` is globally outward minimizing
in `ℍ¹`. -/
theorem IsClassB.isOutwardMinimizing {B : Set (ℝ × ℝ × ℝ)} {δ H₀ : ℝ}
    (hB : IsClassB B δ H₀) : IsOutwardMinimizing B univ :=
  ⟨hB.isCaccioppoliSet, subset_univ B, fun _ hF hBF _ ↦
    le_self_add.trans (hB.horizPerim_ge_add_volume_sdiff hF hBF)⟩

/-- Every parabolic dilation `symmDilation μ '' B` (`μ > 0`) of `B ∈ ℬ` is outward minimizing
in `ℍ¹`. -/
theorem IsClassB.isOutwardMinimizing_symmDilation {B : Set (ℝ × ℝ × ℝ)} {δ H₀ μ : ℝ}
    (hB : IsClassB B δ H₀) (hμ : 0 < μ) :
    IsOutwardMinimizing (Heisenberg.symmDilation μ '' B) univ :=
  (hB.symmDilation hμ).isOutwardMinimizing

/-- **Quantitative outward minimality (general intersection form)**: if `B ∈ ℬ` has lower
horizontal mean curvature bound `δ ≥ 0`, then for every `ℍ`-Caccioppoli set `G` and `μ > 0`,
`P_ℍ(G ∩ δ_μ(B)) +`
`(ENNReal.ofReal δ / max (dilationSup B G) (ENNReal.ofReal μ)) * |G \ δ_μ(B)| ≤ P_ℍ(G)`. -/
theorem IsClassB.horizPerim_ge_inter_add_volume_sdiff {B G : Set (ℝ × ℝ × ℝ)}
    {δ H₀ μ : ℝ} (hB : IsClassB B δ H₀) (hG : IsCaccioppoliSet G) (hμ : 0 < μ) :
    horizPerim (G ∩ Heisenberg.symmDilation μ '' B) univ +
        ENNReal.ofReal δ / max (dilationSup B G) (ENNReal.ofReal μ) *
          volume (G \ Heisenberg.symmDilation μ '' B) ≤
      horizPerim G univ := by
  let Bμ := Heisenberg.symmDilation μ '' B
  have hBμ : IsClassB Bμ (δ / μ) (H₀ / μ) := hB.symmDilation hμ
  have hBμ_cacc : IsCaccioppoliSet Bμ := hBμ.isCaccioppoliSet
  have hU_cacc : IsCaccioppoliSet (G ∪ Bμ) :=
    ⟨hG.1.union hBμ_cacc.1,
      (measure_union_le G Bμ).trans_lt (ENNReal.add_lt_top.mpr ⟨hG.2.1, hBμ_cacc.2.1⟩),
      (horizPerim_union_le isOpen_univ (by rw [Measure.restrict_univ]; exact hG.1)
        (by rw [Measure.restrict_univ]; exact hBμ_cacc.1)).trans_lt
        (ENNReal.add_lt_top.mpr ⟨hG.2.2, hBμ_cacc.2.2⟩)⟩
  have ⟨_, _, _, _, Φμ, _, _, _, _, _, _, _, hStμ, _⟩ := hBμ
  have hsup_eq : dilationSup Bμ (G ∪ Bμ) =
      max (dilationSup B G) (ENNReal.ofReal μ) / ENNReal.ofReal μ := by
    rw [dilationSup_union_self hStμ (volume_pos_of_isClassB hBμ) hBμ_cacc.2.1,
      dilationSup_symmDilation hμ]
    have hμ_ne0 : ENNReal.ofReal μ ≠ 0 := (ENNReal.ofReal_pos.mpr hμ).ne'
    have hμ_top : ENNReal.ofReal μ ≠ ⊤ := ENNReal.ofReal_ne_top
    have h1 : (1 : ℝ≥0∞) = ENNReal.ofReal μ / ENNReal.ofReal μ :=
      (ENNReal.div_self hμ_ne0 hμ_top).symm
    conv_lhs => rw [h1]
    simp only [div_eq_mul_inv, max_mul]
  have hquot_eq : ENNReal.ofReal (δ / μ) / dilationSup Bμ (G ∪ Bμ) =
      ENNReal.ofReal δ / max (dilationSup B G) (ENNReal.ofReal μ) := by
    have hμ_ne0 : ENNReal.ofReal μ ≠ 0 := (ENNReal.ofReal_pos.mpr hμ).ne'
    have hμ_top : ENNReal.ofReal μ ≠ ⊤ := ENNReal.ofReal_ne_top
    rw [hsup_eq, ENNReal.ofReal_div_of_pos hμ]
    set M := max (dilationSup B G) (ENNReal.ofReal μ)
    rcases eq_top_or_lt_top M with hMt | hMt
    · simp [hMt, ENNReal.top_div_of_lt_top hμ_top.lt_top]
    · have hM0 : M ≠ 0 := (lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hμ) (le_max_right _ _)).ne'
      have hdiv0 : M / ENNReal.ofReal μ ≠ 0 := ENNReal.div_ne_zero.mpr ⟨hM0, hμ_top⟩
      have hdiv_top : M / ENNReal.ofReal μ ≠ ⊤ := ENNReal.div_ne_top hMt.ne hμ_ne0
      have hprod : ENNReal.ofReal δ / M * (M / ENNReal.ofReal μ) =
          ENNReal.ofReal δ / ENNReal.ofReal μ := by
        rw [div_eq_mul_inv M (ENNReal.ofReal μ), ← mul_assoc,
          ENNReal.div_mul_cancel hM0 hMt.ne, ← div_eq_mul_inv]
      refine le_antisymm ?_ ?_
      · rw [ENNReal.div_le_iff_le_mul (Or.inl hdiv0) (Or.inl hdiv_top), hprod]
      · rw [ENNReal.le_div_iff_mul_le (Or.inl hdiv0) (Or.inl hdiv_top), hprod]
  have hsup := hBμ.horizPerim_ge_add_volume_sdiff hU_cacc subset_union_right
  rw [union_sdiff_right, hquot_eq] at hsup
  have hsubmod := horizPerim_inter_add_union_le isOpen_univ
    (by rw [Measure.restrict_univ]; exact hG.1)
    (by rw [Measure.restrict_univ]; exact hBμ_cacc.1)
  have hsum : horizPerim (G ∩ Bμ) univ +
      ENNReal.ofReal δ / max (dilationSup B G) (ENNReal.ofReal μ) * volume (G \ Bμ) +
      horizPerim Bμ univ ≤ horizPerim G univ + horizPerim Bμ univ := by
    calc horizPerim (G ∩ Bμ) univ +
          ENNReal.ofReal δ / max (dilationSup B G) (ENNReal.ofReal μ) * volume (G \ Bμ) +
          horizPerim Bμ univ
        = horizPerim (G ∩ Bμ) univ + (horizPerim Bμ univ +
          ENNReal.ofReal δ / max (dilationSup B G) (ENNReal.ofReal μ) * volume (G \ Bμ)) := by
          ac_rfl
      _ ≤ horizPerim (G ∩ Bμ) univ + horizPerim (G ∪ Bμ) univ := add_le_add_right hsup _
      _ ≤ horizPerim G univ + horizPerim Bμ univ := hsubmod
  exact (ENNReal.add_le_add_iff_right hBμ_cacc.2.2.ne).mp hsum

/-- **Quantitative outward minimality (unit-scale intersection form)**:
specialization of `IsClassB.horizPerim_ge_inter_add_volume_sdiff` at `μ = 1`. -/
theorem IsClassB.horizPerim_ge_inter_add_volume_sdiff_one {B G : Set (ℝ × ℝ × ℝ)}
    {δ H₀ : ℝ} (hB : IsClassB B δ H₀) (hG : IsCaccioppoliSet G) :
    horizPerim (G ∩ B) univ + ENNReal.ofReal δ / max (dilationSup B G) 1 * volume (G \ B) ≤
      horizPerim G univ := by
  have h := hB.horizPerim_ge_inter_add_volume_sdiff hG zero_lt_one
  have himg : Heisenberg.symmDilation 1 '' B = B := by ext p; simp
  simpa [himg] using h

/-- Real-valued quantitative outward minimality corollary when `G ⊆ symmDilation l '' B`
(`l > 0`) and `0 < μ ≤ l`:
`P_ℍ(G ∩ δ_μ(B)).toReal + (δ / l) * |G \ δ_μ(B)|.toReal ≤ P_ℍ(G).toReal`. -/
theorem IsClassB.horizPerim_toReal_ge_inter_add_volume_sdiff {B G : Set (ℝ × ℝ × ℝ)}
    {δ H₀ μ l : ℝ} (hB : IsClassB B δ H₀) (hG : IsCaccioppoliSet G) (hμ : 0 < μ)
    (hμl : μ ≤ l) (hGl : G ⊆ Heisenberg.symmDilation l '' B) :
    (horizPerim (G ∩ Heisenberg.symmDilation μ '' B) univ).toReal +
        (δ / l) * (volume (G \ Heisenberg.symmDilation μ '' B)).toReal ≤
      (horizPerim G univ).toReal := by
  have hl : 0 < l := hμ.trans_le hμl
  have hmax : max (dilationSup B G) (ENNReal.ofReal μ) ≤ ENNReal.ofReal l :=
    max_le (dilationSup_le_of_subset hl hGl) (ENNReal.ofReal_le_ofReal hμl)
  have hdiv : ENNReal.ofReal (δ / l) ≤
      ENNReal.ofReal δ / max (dilationSup B G) (ENNReal.ofReal μ) := by
    rw [ENNReal.ofReal_div_of_pos hl]
    exact ENNReal.div_le_div_left hmax _
  have hmul : ENNReal.ofReal (δ / l) * volume (G \ Heisenberg.symmDilation μ '' B) ≤
      ENNReal.ofReal δ / max (dilationSup B G) (ENNReal.ofReal μ) *
        volume (G \ Heisenberg.symmDilation μ '' B) := by gcongr
  have hle := (add_le_add_right hmul _).trans
    (hB.horizPerim_ge_inter_add_volume_sdiff hG hμ)
  have hfin1 : horizPerim (G ∩ Heisenberg.symmDilation μ '' B) univ ≠ ⊤ := by
    have hBμ := (hB.symmDilation hμ).isCaccioppoliSet
    exact ((horizPerim_inter_le isOpen_univ (by rw [Measure.restrict_univ]; exact hG.1)
      (by rw [Measure.restrict_univ]; exact hBμ.1)).trans_lt
      (ENNReal.add_lt_top.mpr ⟨hG.2.2, hBμ.2.2⟩)).ne
  have hfin2 : volume (G \ Heisenberg.symmDilation μ '' B) ≠ ⊤ :=
    ((measure_mono sdiff_subset).trans_lt hG.2.1).ne
  have hreal := ENNReal.toReal_mono hG.2.2.ne hle
  rw [ENNReal.toReal_add hfin1 (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin2),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (div_nonneg hB.1 hl.le)] at hreal
  exact hreal

/-- Left translations in `ℍ¹` preserve `IsOutwardMinimizing · univ`. -/
theorem IsOutwardMinimizing.image_symmLeftMul {E : Set (ℝ × ℝ × ℝ)}
    (hE : IsOutwardMinimizing E univ) (g : ℝ × ℝ × ℝ) :
    IsOutwardMinimizing (symmLeftMul g '' E) univ := by
  have hmp_inv : MeasurePreserving (symmLeftMul (symmInv g)) volume volume :=
    measurePreserving_symmLeftMul (symmInv g)
  have hpre : ∀ S : Set (ℝ × ℝ × ℝ),
      symmLeftMul (symmInv g) ⁻¹' S = symmLeftMul g '' S := fun S ↦ by
    ext q; simp only [mem_preimage, mem_image]
    exact ⟨fun h ↦ ⟨symmLeftMul (symmInv g) q, h, symmLeftMul_cancel_inv g q⟩,
      by rintro ⟨w, hw, rfl⟩; rwa [symmLeftMul_inv_cancel g w]⟩
  have hvol_img : ∀ S : Set (ℝ × ℝ × ℝ), NullMeasurableSet S volume →
      volume (symmLeftMul g '' S) = volume S := fun S hS ↦ by
    rw [← hpre S]; exact hmp_inv.measure_preimage hS
  have hnm_img : ∀ S : Set (ℝ × ℝ × ℝ), NullMeasurableSet S volume →
      NullMeasurableSet (symmLeftMul g '' S) volume := fun S hS ↦ by
    rw [← hpre S]; exact hS.preimage hmp_inv.quasiMeasurePreserving
  have hE_cacc : IsCaccioppoliSet (symmLeftMul g '' E) :=
    ⟨hnm_img E hE.1.1, by rw [hvol_img E hE.1.1]; exact hE.1.2.1,
      by rw [horizPerim_image_symmLeftMul_univ]; exact hE.1.2.2⟩
  refine ⟨hE_cacc, subset_univ _, fun F hF hEF _ ↦ ?_⟩
  let F' : Set (ℝ × ℝ × ℝ) := symmLeftMul (symmInv g) '' F
  have hF_eq : symmLeftMul g '' F' = F := by
    ext q; simp only [F', mem_image]
    exact ⟨by rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩; rwa [symmLeftMul_cancel_inv g w],
      fun hq ↦ ⟨symmLeftMul (symmInv g) q, ⟨q, hq, rfl⟩, symmLeftMul_cancel_inv g q⟩⟩
  have hF'_cacc : IsCaccioppoliSet F' := by
    have hmp_g : MeasurePreserving (symmLeftMul g) volume volume := measurePreserving_symmLeftMul g
    have hpre' : symmLeftMul g ⁻¹' F = F' := by
      ext q; simp only [F', mem_preimage, mem_image]
      exact ⟨fun h ↦ ⟨symmLeftMul g q, h, symmLeftMul_inv_cancel g q⟩,
        by rintro ⟨w, hw, rfl⟩; rwa [symmLeftMul_cancel_inv g w]⟩
    refine ⟨hpre' ▸ hF.1.preimage hmp_g.quasiMeasurePreserving, ?_, ?_⟩
    · rw [← hpre', hmp_g.measure_preimage hF.1]; exact hF.2.1
    · rw [horizPerim_image_symmLeftMul_univ]; exact hF.2.2
  have hEF' : E ⊆ F' := fun q hq ↦
    ⟨symmLeftMul g q, hEF ⟨q, hq, rfl⟩, symmLeftMul_inv_cancel g q⟩
  rw [horizPerim_image_symmLeftMul_univ, ← hF_eq, horizPerim_image_symmLeftMul_univ]
  exact hE.2.2 F' hF'_cacc hEF' (subset_univ _)

end QuantitativeOutwardMinimality

/-! ### 2. Korányi Balls in Class `ℬ` and Outward Minimality -/

section KoranyiClassB

/-- Every Korányi ball `koranyiBall R` (`R > 0`) belongs to class `ℬ` with curvature bounds
`δ = 0` and `H₀ = 3 / R`. -/
theorem isClassB_koranyiBall {R : ℝ} (hR : 0 < R) :
    IsClassB (koranyiBall R) 0 (3 / R) := by
  let f : ℝ → ℝ := koranyiProfile R
  let F : ℝ × ℝ × ℝ → ℝ := fun p ↦ (p.1 ^ 2 + p.2.1 ^ 2) ^ 2 + 16 * p.2.2 ^ 2 - R ^ 4
  have hBeq : koranyiBall R = axialDomain R f := by
    ext ⟨x, y, z⟩
    simp only [mem_koranyiBall_iff, mem_axialDomain_iff, f, koranyiProfile_def]
    constructor
    · intro h
      have hr4 : (x ^ 2 + y ^ 2) ^ 2 < R ^ 4 := by nlinarith [sq_nonneg z]
      have hr2 : x ^ 2 + y ^ 2 < R ^ 2 := by
        by_contra hge; push Not at hge
        exact hr4.not_ge (by simpa [← pow_mul] using pow_le_pow_left₀ (sq_nonneg R) hge 2)
      refine ⟨hr2, ?_⟩
      have hsq_r : √(x ^ 2 + y ^ 2) ^ 4 = (x ^ 2 + y ^ 2) ^ 2 := by
        rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt (by positivity)]
      rw [hsq_r]
      have hpos : 0 < R ^ 4 - (x ^ 2 + y ^ 2) ^ 2 := by linarith
      have hz2 : (4 * |z|) ^ 2 < √(R ^ 4 - (x ^ 2 + y ^ 2) ^ 2) ^ 2 := by
        rw [Real.sq_sqrt hpos.le,
          show (4 * |z|) ^ 2 = 16 * z ^ 2 by rw [mul_pow, sq_abs]; norm_num]
        linarith
      linarith [lt_of_pow_lt_pow_left₀ 2 (Real.sqrt_nonneg _) hz2]
    · rintro ⟨hr2, hz⟩
      have hsq_r : √(x ^ 2 + y ^ 2) ^ 4 = (x ^ 2 + y ^ 2) ^ 2 := by
        rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt (by positivity)]
      rw [hsq_r] at hz
      have hr4 : (x ^ 2 + y ^ 2) ^ 2 < R ^ 4 := by
        simpa [← pow_mul] using pow_lt_pow_left₀ hr2 (by positivity) two_ne_zero
      have hz4 : 4 * |z| < √(R ^ 4 - (x ^ 2 + y ^ 2) ^ 2) := by linarith
      have hsq := pow_lt_pow_left₀ hz4 (by positivity) two_ne_zero
      rw [Real.sq_sqrt (by linarith),
        show (4 * |z|) ^ 2 = 16 * z ^ 2 by rw [mul_pow, sq_abs]; norm_num] at hsq
      linarith
  have hf_cont : ContinuousOn f (Icc 0 R) := by
    change ContinuousOn (fun r ↦ (1 / 4) * √(R ^ 4 - r ^ 4)) (Icc 0 R); fun_prop
  have hf_pos : ∀ r ∈ Ico 0 R, 0 < f r := fun r hr ↦ by
    rw [show f r = (1 / 4) * √(R ^ 4 - r ^ 4) from rfl]
    have hr4 : r ^ 4 < R ^ 4 := pow_lt_pow_left₀ hr.2 hr.1 (by decide)
    exact mul_pos (by norm_num) (Real.sqrt_pos.mpr (by linarith))
  have hf_R : f R = 0 := by simp [f]
  have hf_cd2 : ContDiffOn ℝ 2 f (Ioo 0 R) := fun r hr ↦ ContDiffAt.contDiffWithinAt <| by
    have hr4 : r ^ 4 < R ^ 4 := pow_lt_pow_left₀ hr.2 hr.1.le (by decide)
    have hpos : (R ^ 4 - r ^ 4) ≠ 0 := (sub_pos.mpr hr4).ne'
    change ContDiffAt ℝ 2 (fun t ↦ (1 / 4 : ℝ) * √(R ^ 4 - t ^ 4)) r
    exact contDiffAt_const.mul ((Real.contDiffAt_sqrt hpos).comp r (by fun_prop))
  have hint : IntegrableOn (fun r ↦ r * √(deriv f r ^ 2 + r ^ 2 / 4)) (Ioo 0 R) volume := by
    have hderiv : ∀ r ∈ Ioo 0 R, deriv f r = -r ^ 3 / (2 * √(R ^ 4 - r ^ 4)) :=
        fun r hr ↦ by
      have hr4 : r ^ 4 < R ^ 4 := pow_lt_pow_left₀ hr.2 hr.1.le (by decide)
      have hpos : 0 < R ^ 4 - r ^ 4 := sub_pos.mpr hr4
      have hd : HasDerivAt f ((1 / 4) * (-(4 * r ^ 3) / (2 * √(R ^ 4 - r ^ 4)))) r := by
        have hp : HasDerivAt (fun t : ℝ ↦ R ^ 4 - t ^ 4) (-(4 * r ^ 3)) r := by
          simpa using (hasDerivAt_pow 4 r).const_sub (R ^ 4)
        exact (hp.sqrt hpos.ne').const_mul (1 / 4)
      rw [hd.deriv]; ring
    have hcongr : EqOn (fun r ↦ r * √(deriv f r ^ 2 + r ^ 2 / 4))
        (fun r ↦ (R ^ 2 / 2) * (r ^ 2 / √(R ^ 4 - r ^ 4))) (Ioo 0 R) := fun r hr ↦ by
      dsimp only
      have hr4 : r ^ 4 < R ^ 4 := pow_lt_pow_left₀ hr.2 hr.1.le (by decide)
      have hpos : 0 < R ^ 4 - r ^ 4 := sub_pos.mpr hr4
      have hsq_pos := Real.sqrt_pos.mpr hpos
      have hrR_nn : 0 ≤ r * R ^ 2 := mul_nonneg hr.1.le (sq_nonneg R)
      rw [hderiv r hr,
        show (-r ^ 3 / (2 * √(R ^ 4 - r ^ 4))) ^ 2 + r ^ 2 / 4 =
          (r * R ^ 2) ^ 2 / (4 * (R ^ 4 - r ^ 4)) by
          field_simp [hpos.ne', hsq_pos.ne']; rw [Real.sq_sqrt hpos.le]; ring,
        Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hrR_nn,
        show 4 * (R ^ 4 - r ^ 4) = 2 ^ 2 * (R ^ 4 - r ^ 4) by ring,
        Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
      field_simp [hsq_pos.ne']
    have hsub : IntervalIntegrable (fun r : ℝ ↦ (R - r) ^ (-(1 / 2 : ℝ))) volume 0 R := by
      simpa using (((intervalIntegrable_iff_integrableOn_Ioo_of_le hR.le).mpr
        ((intervalIntegral.integrableOn_Ioo_rpow_iff hR).mpr (by norm_num))).comp_sub_left R).symm
    have hbase : IntegrableOn (fun r ↦ r ^ 2 / √(R ^ 4 - r ^ 4)) (Ioo 0 R) volume := by
      refine (((intervalIntegrable_iff_integrableOn_Ioo_of_le hR.le).mp hsub).const_mul
        (R ^ 2 / √(R ^ 3))).mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
      have hRm : 0 < R - r := sub_pos.mpr hr.2
      have hR3 : 0 < R ^ 3 := pow_pos hR 3
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have hge : R ^ 3 * (R - r) ≤ R ^ 4 - r ^ 4 := by
        have hfac : R ^ 4 - r ^ 4 - R ^ 3 * (R - r) =
            (R - r) * (r * (R ^ 2 + R * r + r ^ 2)) := by ring
        have hnn : 0 ≤ (R - r) * (r * (R ^ 2 + R * r + r ^ 2)) :=
          mul_nonneg hRm.le (mul_nonneg hr.1.le
            (add_nonneg (add_nonneg (sq_nonneg R) (mul_nonneg hR.le hr.1.le)) (sq_nonneg r)))
        linarith
      refine (div_le_div₀ (sq_nonneg R) (pow_le_pow_left₀ hr.1.le hr.2.le 2)
        (mul_pos (Real.sqrt_pos.mpr hR3) (Real.sqrt_pos.mpr hRm))
        (by rw [← Real.sqrt_mul hR3.le]; exact Real.sqrt_le_sqrt hge)).trans_eq ?_
      rw [Real.rpow_neg hRm.le, ← Real.sqrt_eq_rpow]
      field_simp [(Real.sqrt_pos.mpr hR3).ne', (Real.sqrt_pos.mpr hRm).ne']
    exact IntegrableOn.congr_fun (hbase.const_mul (R ^ 2 / 2)) (fun _ hr ↦ (hcongr hr).symm)
      measurableSet_Ioo
  have hSt : IsStrictlyParabolicStarshaped (koranyiBall R) F :=
    koranyiBall_isStrictlyParabolicStarshaped hR
  have hF2 : ContDiffOn ℝ 2 F {p | p.1 ^ 2 + p.2.1 ^ 2 ≠ 0} := by
    change ContDiffOn ℝ 2 (fun p : ℝ × ℝ × ℝ ↦
      (p.1 ^ 2 + p.2.1 ^ 2) ^ 2 + 16 * p.2.2 ^ 2 - R ^ 4) _; fun_prop
  have hgrad : ∀ p ∈ frontier (koranyiBall R),
      p.1 ^ 2 + p.2.1 ^ 2 ≠ 0 → horizGrad F p ≠ 0 := by
    intro p hp hne
    have hFp : (p.1 ^ 2 + p.2.1 ^ 2) ^ 2 + 16 * p.2.2 ^ 2 = R ^ 4 := by
      rw [hSt.2.2.2.2.1] at hp; dsimp [F] at hp; linarith
    have h1 := ((hasDerivAt_pow 2 p.1).hasFDerivAt.comp p
      (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt)
    have h2 := ((hasDerivAt_pow 2 p.2.1).hasFDerivAt.comp p
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt)
    have h3 := ((hasDerivAt_pow 2 p.2.2).hasFDerivAt.comp p
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt)
    have hfd := (((hasDerivAt_pow 2 (p.1 ^ 2 + p.2.1 ^ 2)).hasFDerivAt.comp p (h1.add h2)).add
      (h3.const_mul 16) |>.sub (hasFDerivAt_const (R ^ 4) p)).fderiv
    change fderiv ℝ F p = _ at hfd
    have hgx : derivX F p = 4 * (p.1 ^ 2 + p.2.1 ^ 2) * p.1 - 16 * p.2.1 * p.2.2 := by
      rw [derivX_def, hfd]; simp [vecX_def]; ring
    have hgy : derivY F p = 4 * (p.1 ^ 2 + p.2.1 ^ 2) * p.2.1 + 16 * p.1 * p.2.2 := by
      rw [derivY_def, hfd]; simp [vecY_def]; ring
    have hsq_pos : 0 < (horizGrad F p).1 ^ 2 + (horizGrad F p).2 ^ 2 := by
      rw [horizGrad_def]; dsimp only; rw [hgx, hgy]
      have hid : (4 * (p.1 ^ 2 + p.2.1 ^ 2) * p.1 - 16 * p.2.1 * p.2.2) ^ 2 +
          (4 * (p.1 ^ 2 + p.2.1 ^ 2) * p.2.1 + 16 * p.1 * p.2.2) ^ 2 =
          16 * (p.1 ^ 2 + p.2.1 ^ 2) * ((p.1 ^ 2 + p.2.1 ^ 2) ^ 2 + 16 * p.2.2 ^ 2) := by ring
      rw [hid, hFp]
      have hr_pos : 0 < p.1 ^ 2 + p.2.1 ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm hne)
      positivity
    intro h0; rw [h0] at hsq_pos; norm_num at hsq_pos
  refine ⟨le_rfl, by positivity, R, f, F, hR, hBeq, hf_cont, hf_pos, hf_R, hf_cd2, hint, hSt, hF2,
    fun p hp hne ↦ ⟨hgrad p hp hne, ?_⟩⟩
  exact levelSetHorizMeanCurv_mem_Icc_of_axialDomain hR hf_cont hf_pos hf_R hf_cd2
    (fun r hr ↦ axialHorizMeanCurv_koranyiProfile_bounds hr.1 hr.2) hF2
    (hBeq.symm.trans hSt.2.2.2.1) (fun q hq hqne ↦ hgrad q (hBeq ▸ hq) hqne) (hBeq ▸ hp) hne

/-- Every Korányi ball `koranyiBall R` (`R > 0`) is an `ℍ`-Caccioppoli set. -/
theorem isCaccioppoliSet_koranyiBall {R : ℝ} (hR : 0 < R) : IsCaccioppoliSet (koranyiBall R) :=
  (isClassB_koranyiBall hR).isCaccioppoliSet

/-- Every Korányi ball `koranyiBall R` (`R > 0`) is globally outward minimizing in `ℍ¹`. -/
theorem isOutwardMinimizing_koranyiBall {R : ℝ} (hR : 0 < R) :
    IsOutwardMinimizing (koranyiBall R) univ :=
  (isClassB_koranyiBall hR).isOutwardMinimizing

/-- Every left-translated Korányi ball `symmLeftMul g '' koranyiBall R` (`R > 0`) is globally
outward minimizing in `ℍ¹`. -/
theorem isOutwardMinimizing_symmLeftMul_koranyiBall {R : ℝ} (hR : 0 < R) (g : ℝ × ℝ × ℝ) :
    IsOutwardMinimizing (symmLeftMul g '' koranyiBall R) univ :=
  (isOutwardMinimizing_koranyiBall hR).image_symmLeftMul g

end KoranyiClassB

end Heisenberg
