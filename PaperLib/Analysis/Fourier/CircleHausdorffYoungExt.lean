/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.MeasureTheory.Function.Holder

import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
import TauCeti.Analysis.Fourier.AddCircle
import TauCeti.MeasureTheory.Function.LpSeminorm.Count
import TauCeti.MeasureTheory.Integral.RieszThorin

/-!
# Analysis and Synthesis Hausdorff–Young Inequalities on `AddCircle T`

For a period `T > 0`, let `AddCircle T = ℝ ⧸ (ℤ • T)` be equipped with its normalized probability
Haar measure `AddCircle.haarAddCircle`. By interpolating via the Riesz–Thorin theorem between the
`L¹ → ℓ^∞` / `ℓ¹ → L^∞` sup-norm bounds and Parseval's `L² ≃ₗᵢ ℓ²` Hilbert-basis isometry
`fourierBasis`, this module establishes both directions of the Hausdorff–Young inequality on
`AddCircle T` under standard Lean axioms, together with real-interval transfers to `(a, a + T)` and
`(-π, π)`:

1. **Analysis Hausdorff–Young inequality** (`1 ≤ p ≤ 2`, `p⁻¹ + q⁻¹ = 1`):
   * `MeasureTheory.eLpNorm_fourierCoeff_le`:
     `eLpNorm (fourierCoeff f) q Measure.count ≤ eLpNorm f p (AddCircle.haarAddCircle (T := T))`.
   * `MeasureTheory.summable_norm_fourierCoeff_rpow` and
     `MeasureTheory.rpow_tsum_norm_fourierCoeff_le`: real-exponent `ℓ^q` summability and series
     norm bound `(∑' k : ℤ, ‖fourierCoeff f k‖ ^ q) ^ (1 / q) ≤ ‖f‖_{L^p}`.
2. **Synthesis Hausdorff–Young inequality** (`1 ≤ p' ≤ 2 ≤ p`, `(p')⁻¹ + p⁻¹ = 1`):
   * `MeasureTheory.eLpNorm_fourierBasis_repr_symm_le` and
     `MeasureTheory.memLp_fourierBasis_repr_symm`: `L^p` bound for the `L²` Fourier synthesis
     isometry `(fourierBasis (T := T)).repr.symm` on `ℓ²(ℤ)`.
   * `MeasureTheory.continuous_tsum_fourier`, `MeasureTheory.memLp_tsum_fourier`,
     `MeasureTheory.eLpNorm_tsum_fourier_le`, and `MeasureTheory.eLpNorm_sum_fourier_le`:
     pointwise absolutely convergent Fourier series and finite trigonometric polynomials.
3. **Real-interval transfers on `(a, a + T)` and `(-π, π)`**:
   * `MeasureTheory.memLp_tsum_exp_Ioo` and `MeasureTheory.eLpNorm_tsum_exp_Ioo_le`:
     `L^p` bound on `Set.Ioo a (a + T)` with scaling factor `T ^ (1 / p)`.
   * `MeasureTheory.memLp_tsum_cexp_Ioo_neg_pi_pi` and
     `MeasureTheory.eLpNorm_tsum_cexp_Ioo_neg_pi_pi_le`: `2π`-periodic exponential series
     `θ ↦ ∑' k : ℤ, c k * Complex.exp (k * θ * I)` on `(-π, π)` with factor `(2π) ^ (1 / p)`.
4. **Sharpness at single Fourier modes**:
   * `MeasureTheory.eLpNorm_fourierCoeff_fourier_eq` and
     `MeasureTheory.eLpNorm_tsum_fourier_single_eq`: exact equality on pure characters `fourier n`
     and single-mode sequences `Pi.single n 1`.

## References

* A. Zygmund, *Trigonometric Series*, 3rd ed., Cambridge University Press (2002), Vol. II,
  Chapter XII, §2.
* Y. Katznelson, *An Introduction to Harmonic Analysis*, 3rd ed., Cambridge University Press
  (2004), Chapter IV, §2.
-/

public section

noncomputable section

open MeasureTheory Filter Topology Set AddCircle
open scoped ENNReal NNReal

namespace MeasureTheory

section ExponentHelpers

private theorem two_le_of_holderConjugate {p q : ℝ≥0∞} [hpq : p.HolderConjugate q]
    (hp₂ : p ≤ 2) : 2 ≤ q := by
  have hinv : (2 : ℝ≥0∞)⁻¹ ≤ p⁻¹ := ENNReal.inv_le_inv.mpr hp₂
  have hadd : (2 : ℝ≥0∞)⁻¹ + q⁻¹ ≤ 2⁻¹ + 2⁻¹ := by
    calc
      (2 : ℝ≥0∞)⁻¹ + q⁻¹ ≤ p⁻¹ + q⁻¹ := by gcongr
      _ = 1 := hpq.inv_add_inv_eq_one
      _ = 2⁻¹ + 2⁻¹ := ENNReal.inv_two_add_inv_two.symm
  exact ENNReal.inv_le_inv.mp ((ENNReal.add_le_add_iff_left (by simp)).mp hadd)

private theorem le_two_of_holderConjugate_real {p' p : ℝ} (hpq : p'.HolderConjugate p)
    (hp : 2 ≤ p) : p' ≤ 2 := by
  have hp_inv : p⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ zero_lt_two hp
  have hp'_inv : (2 : ℝ)⁻¹ ≤ p'⁻¹ := by linarith [hpq.inv_add_inv_eq_one]
  have hmul := mul_le_mul_of_nonneg_right hp'_inv hpq.pos.le
  rw [inv_mul_cancel₀ hpq.pos.ne'] at hmul
  linarith

private theorem ennreal_holderConjugate_ofReal {p q : ℝ} (hpq : p.HolderConjugate q) :
    (ENNReal.ofReal p).HolderConjugate (ENNReal.ofReal q) :=
  ENNReal.holderConjugate_iff.mpr <| by
    rw [← ENNReal.ofReal_inv_of_pos hpq.pos, ← ENNReal.ofReal_inv_of_pos hpq.symm.pos,
      ← ENNReal.ofReal_add (inv_nonneg.mpr hpq.pos.le) (inv_nonneg.mpr hpq.symm.pos.le),
      hpq.inv_add_inv_eq_one, ENNReal.ofReal_one]

private theorem memℓp_of_summable {c : ℤ → ℂ} (hc : Summable c) {r : ℝ≥0∞} (hr : 1 ≤ r) :
    Memℓp c r := by
  have h1 : Memℓp c 1 := (memℓp_gen_iff (by simp)).mpr (by simpa using hc.norm)
  exact h1.of_exponent_ge hr

end ExponentHelpers

/-! ### Analysis Hausdorff–Young inequality on `AddCircle T` -/

section Analysis

variable {T : ℝ} [hT : Fact (0 < T)]

private theorem enorm_fourierCoeff_le_eLpNorm_one (f : AddCircle T → ℂ) (k : ℤ) :
    ‖fourierCoeff f k‖ₑ ≤ eLpNorm f 1 (haarAddCircle (T := T)) := by
  by_cases hfm : AEStronglyMeasurable f (haarAddCircle (T := T))
  · rw [fourierCoeff, eLpNorm_one_eq_lintegral_eNorm hfm]
    refine (eNorm_integral_le_lintegral_eNorm _).trans_eq (lintegral_congr fun t ↦ ?_)
    rw [smul_eq_mul, eNorm_mul, eNorm_eq_nnNorm (fourier (-k) t)]
    have hnn : ‖fourier (T := T) (-k) t‖₊ = 1 := NNReal.eq (Circle.norm_coe _)
    rw [hnn, ENNReal.coe_one, one_mul]
  · rw [eLpNorm_of_not_aestronglyMeasurable hfm]
    exact le_top

private theorem eLpNorm_fourierCoeff_top_le (f : AddCircle T → ℂ) :
    eLpNorm (fourierCoeff f) ∞ Measure.count ≤ eLpNorm f 1 (haarAddCircle (T := T)) := by
  rw [eLpNorm_count_top]
  exact iSup_le (enorm_fourierCoeff_le_eLpNorm_one f)

private theorem eLpNorm_fourierCoeff_two_eq (u : Lp ℂ 2 (haarAddCircle (T := T))) :
    eLpNorm (fourierCoeff u) 2 Measure.count = eLpNorm u 2 (haarAddCircle (T := T)) := by
  have hrepr : fourierCoeff u = ⇑((fourierBasis (T := T)).repr u) :=
    funext fun k ↦ (fourierBasis_repr u k).symm
  rw [hrepr, lp.eLpNorm_count, ← ofReal_norm, LinearIsometryEquiv.norm_map, Lp.norm_def,
    ENNReal.ofReal_toReal (Lp.eLpNorm_lt_top u).ne]

private theorem memLp_fourierCoeff_two (u : Lp ℂ 2 (haarAddCircle (T := T))) :
    MemLp (fourierCoeff u) 2 Measure.count := by
  rw [memLp_iff, eLpNorm_fourierCoeff_two_eq]
  exact Lp.eLpNorm_lt_top u

private def fourierAnalysisL2 :
    Lp ℂ 2 (haarAddCircle (T := T)) →L[ℂ] Lp ℂ 2 (Measure.count : Measure ℤ) :=
  let Lmap : Lp ℂ 2 (haarAddCircle (T := T)) →ₗ[ℂ] Lp ℂ 2 (Measure.count : Measure ℤ) :=
    { toFun := fun u ↦ (memLp_fourierCoeff_two u).toLp (fourierCoeff u)
      map_add' := fun u v ↦ Lp.ext <| by
        filter_upwards [(memLp_fourierCoeff_two (u + v)).coeFn_toLp,
          (memLp_fourierCoeff_two u).coeFn_toLp, (memLp_fourierCoeff_two v).coeFn_toLp,
          Lp.coeFn_add ((memLp_fourierCoeff_two u).toLp _)
            ((memLp_fourierCoeff_two v).toLp _)] with k h1 h2 h3 h4
        rw [h1, h4, Pi.add_apply, h2, h3, fourierCoeff_congr_ae (Lp.coeFn_add u v),
          fourierCoeff.add ((Lp.memLp u).integrable one_le_two)
            ((Lp.memLp v).integrable one_le_two), Pi.add_apply]
      map_smul' := fun c u ↦ Lp.ext <| by
        filter_upwards [(memLp_fourierCoeff_two (c • u)).coeFn_toLp,
          (memLp_fourierCoeff_two u).coeFn_toLp,
          Lp.coeFn_smul c ((memLp_fourierCoeff_two u).toLp _)] with k h1 h2 h3
        rw [h1, RingHom.id_apply, h3, Pi.smul_apply, h2,
          fourierCoeff_congr_ae (Lp.coeFn_smul c u), fourierCoeff.const_smul] }
  Lmap.mkContinuous 1 fun u ↦ by
    rw [one_mul, Lp.norm_def, Lp.norm_def]
    change (eLpNorm ((memLp_fourierCoeff_two u).toLp (fourierCoeff u)) 2 Measure.count).toReal ≤ _
    rw [eLpNorm_congr_ae (memLp_fourierCoeff_two u).coeFn_toLp, eLpNorm_fourierCoeff_two_eq]

private theorem coeFn_fourierAnalysisL2 (u : Lp ℂ 2 (haarAddCircle (T := T))) :
    (fourierAnalysisL2 u : ℤ → ℂ) =ᵐ[Measure.count] fourierCoeff u :=
  (memLp_fourierCoeff_two u).coeFn_toLp

private theorem norm_fourierAnalysisL2_le :
    ‖fourierAnalysisL2 (T := T)‖ ≤ (1 : ℝ≥0) := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ ?_
  rw [NNReal.coe_one, one_mul, Lp.norm_def, Lp.norm_def,
    eLpNorm_congr_ae (coeFn_fourierAnalysisL2 u), eLpNorm_fourierCoeff_two_eq]

private theorem eLpNorm_fourierCoeff_le_of_memLp_two {p q : ℝ≥0∞} [p.HolderConjugate q]
    (hp₂ : p ≤ 2) {f : AddCircle T → ℂ} (hf₂ : MemLp f 2 (haarAddCircle (T := T))) :
    eLpNorm (fourierCoeff f) q Measure.count ≤ eLpNorm f p (haarAddCircle (T := T)) := by
  have hq₂ : 2 ≤ q := two_le_of_holderConjugate hp₂
  let g := hf₂.toLp f
  have hgp : MemLp g p (haarAddCircle (T := T)) := (Lp.memLp g).mono_exponent hp₂
  have h0 : ∀ u : Lp ℂ 2 (haarAddCircle (T := T)), Integrable u (haarAddCircle (T := T)) →
      eLpNorm (fourierAnalysisL2 u) ∞ Measure.count ≤
        (1 : ℝ≥0) * eLpNorm u 1 (haarAddCircle (T := T)) := fun u _ ↦ by
    rw [eLpNorm_congr_ae (coeFn_fourierAnalysisL2 u), ENNReal.coe_one, one_mul]
    exact eLpNorm_fourierCoeff_top_le u
  have hRT := ContinuousLinearMap.eLpNorm_apply_le_rpow_mul_rpow_mul_eLpNorm
    (fourierAnalysisL2 (T := T)) h0 norm_fourierAnalysisL2_le hq₂ g hgp
  rw [NNReal.one_rpow, NNReal.one_rpow, mul_one, ENNReal.coe_one, one_mul,
    eLpNorm_congr_ae (coeFn_fourierAnalysisL2 g), eLpNorm_congr_ae hf₂.coeFn_toLp,
    fourierCoeff_congr_ae hf₂.coeFn_toLp] at hRT
  exact hRT

/-- **Analysis Hausdorff–Young inequality on `AddCircle T`.** For Hölder conjugate exponents
`p, q : ℝ≥0∞` with `1 ≤ p ≤ 2` and any `f ∈ L^p(haarAddCircle)`, the Fourier coefficient sequence
satisfies `‖fourierCoeff f‖_{ℓ^q(ℤ)} ≤ ‖f‖_{L^p(haarAddCircle)}`. -/
theorem eLpNorm_fourierCoeff_le {p q : ℝ≥0∞} [p.HolderConjugate q] (hp₂ : p ≤ 2)
    {f : AddCircle T → ℂ} (hf : MemLp f p (haarAddCircle (T := T))) :
    eLpNorm (fourierCoeff f) q Measure.count ≤ eLpNorm f p (haarAddCircle (T := T)) := by
  have hp₁ : 1 ≤ p := ENNReal.HolderTriple.le p q 1
  have hfm := hf.aestronglyMeasurable
  set f' := hfm.mk f
  have hff' : f =ᵐ[haarAddCircle (T := T)] f' := hfm.ae_eq_mk
  have hf'p : MemLp f' p (haarAddCircle (T := T)) := hf.ae_eq hff'
  have hf'₁ : Integrable f' (haarAddCircle (T := T)) := hf'p.integrable hp₁
  have hf'm : StronglyMeasurable f' := hfm.stronglyMeasurable_mk
  rw [fourierCoeff_congr_ae hff', eLpNorm_congr_ae hff']
  have hp_top : p ≠ ∞ := (hp₂.trans_lt ENNReal.ofNat_lt_top).ne
  set g : ℕ → SimpleFunc (AddCircle T) ℂ := fun n ↦
    SimpleFunc.approxOn f' hf'm.measurable (range f' ∪ {0}) 0 (by simp) n
  have hcl : ∀ᵐ x ∂(haarAddCircle (T := T)), f' x ∈ closure (range f' ∪ {0}) :=
    ae_of_all _ fun x ↦ subset_closure (Or.inl (mem_range_self x))
  have hg₁ : Tendsto (fun n ↦ eLpNorm (⇑(g n) - f') 1 (haarAddCircle (T := T)))
      atTop (𝓝 0) :=
    SimpleFunc.tendsto_approxOn_Lp_eLpNorm hf'm.measurable _ ENNReal.one_ne_top hcl
      (by simpa using (memLp_one_iff_integrable.mpr hf'₁).eLpNorm_lt_top)
  have hgp : Tendsto (fun n ↦ eLpNorm (⇑(g n) - f') p (haarAddCircle (T := T)))
      atTop (𝓝 0) :=
    SimpleFunc.tendsto_approxOn_Lp_eLpNorm hf'm.measurable _ hp_top hcl
      (by simpa using hf'p.eLpNorm_lt_top)
  have hlim : ∀ k : ℤ,
      Tendsto (fun n ↦ fourierCoeff (g n) k) atTop (𝓝 (fourierCoeff f' k)) := by
    intro k
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := ENNReal.tendsto_atTop_zero.mp hg₁ (ENNReal.ofReal (ε / 2))
      (ENNReal.ofReal_pos.mpr (half_pos hε))
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [dist_eq_norm]
    have hg_int : Integrable (g n) (haarAddCircle (T := T)) :=
      (g n).integrable_of_isFiniteMeasure
    have hdiff : fourierCoeff (g n) k - fourierCoeff f' k =
        fourierCoeff (⇑(g n) - f') k := by
      have hsub : ⇑(g n) - f' = ⇑(g n) + (-1 : ℂ) • f' := by
        funext x
        simp [sub_eq_add_neg]
      rw [hsub, fourierCoeff.add hg_int (hf'₁.smul (-1)), Pi.add_apply,
        fourierCoeff.const_smul, neg_one_smul, sub_eq_add_neg]
    rw [hdiff]
    have hle : ‖fourierCoeff (⇑(g n) - f') k‖ₑ ≤ ENNReal.ofReal (ε / 2) :=
      (enorm_fourierCoeff_le_eLpNorm_one _ k).trans (hN n hn)
    rw [← ofReal_norm] at hle
    linarith [(ENNReal.ofReal_le_ofReal_iff (half_pos hε).le).mp hle]
  calc
    eLpNorm (fourierCoeff f') q Measure.count
      ≤ atTop.liminf fun n ↦ eLpNorm (fourierCoeff (g n)) q Measure.count :=
        Lp.eLpNorm_lim_le_liminf_eLpNorm (fun _ ↦ .of_discrete) _ .of_discrete (ae_of_all _ hlim)
    _ ≤ atTop.liminf fun n ↦ eLpNorm f' p (haarAddCircle (T := T)) +
          eLpNorm (⇑(g n) - f') p (haarAddCircle (T := T)) := by
        refine liminf_le_liminf (Filter.Eventually.of_forall fun n ↦ ?_)
        have hgn₂ : MemLp (g n) 2 (haarAddCircle (T := T)) :=
          ((g n).memLp_top (haarAddCircle (T := T))).mono_exponent le_top
        refine (eLpNorm_fourierCoeff_le_of_memLp_two hp₂ hgn₂).trans ?_
        calc
          eLpNorm (g n) p (haarAddCircle (T := T))
            = eLpNorm (f' + (⇑(g n) - f')) p (haarAddCircle (T := T)) := by rw [add_sub_cancel]
          _ ≤ _ := eLpNorm_add_le hp₁
    _ = eLpNorm f' p (haarAddCircle (T := T)) := by
        simpa using (tendsto_const_nhds.add hgp).liminf_eq

/-- For real Hölder conjugate exponents `1 < p ≤ 2` and `q = p / (p - 1)`, the `q`-th powers of
the norms of the Fourier coefficients of any `f ∈ L^p(haarAddCircle)` are summable over `ℤ`. -/
theorem summable_norm_fourierCoeff_rpow {p q : ℝ} (hpq : p.HolderConjugate q) (hp₂ : p ≤ 2)
    {f : AddCircle T → ℂ}
    (hf : MemLp f (ENNReal.ofReal p) (haarAddCircle (T := T))) :
    Summable fun k : ℤ ↦ ‖fourierCoeff f k‖ ^ q := by
  let _ : (ENNReal.ofReal p).HolderConjugate (ENNReal.ofReal q) :=
    ennreal_holderConjugate_ofReal hpq
  have hp2 : ENNReal.ofReal p ≤ 2 := by simpa using ENNReal.ofReal_le_ofReal hp₂
  have hlt : eLpNorm (fourierCoeff f) (ENNReal.ofReal q) Measure.count < ∞ :=
    (eLpNorm_fourierCoeff_le (q := ENNReal.ofReal q) hp2 hf).trans_lt hf.eLpNorm_lt_top
  have hq0 : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr hpq.symm.pos).ne'
  have hmem : Memℓp (fourierCoeff f) (ENNReal.ofReal q) :=
    (memℓp_iff_eLpNorm_count_lt_top hq0).mpr hlt
  have hq_toReal : (ENNReal.ofReal q).toReal = q := ENNReal.toReal_ofReal hpq.symm.pos.le
  simpa [hq_toReal] using (memℓp_gen_iff (by rw [hq_toReal]; exact hpq.symm.pos)).mp hmem

/-- Real-exponent Hausdorff–Young inequality for Fourier coefficients on `AddCircle T`: for real
Hölder conjugate exponents `1 < p ≤ 2` and `q = p / (p - 1)`,
`(∑' k : ℤ, ‖fourierCoeff f k‖ ^ q) ^ (1 / q) ≤ ‖f‖_{L^p(haarAddCircle)}`. -/
theorem rpow_tsum_norm_fourierCoeff_le {p q : ℝ} (hpq : p.HolderConjugate q) (hp₂ : p ≤ 2)
    {f : AddCircle T → ℂ}
    (hf : MemLp f (ENNReal.ofReal p) (haarAddCircle (T := T))) :
    (∑' k : ℤ, ‖fourierCoeff f k‖ ^ q) ^ (1 / q) ≤
      (eLpNorm f (ENNReal.ofReal p) (haarAddCircle (T := T))).toReal := by
  let _ : (ENNReal.ofReal p).HolderConjugate (ENNReal.ofReal q) :=
    ennreal_holderConjugate_ofReal hpq
  have hp2 : ENNReal.ofReal p ≤ 2 := by simpa using ENNReal.ofReal_le_ofReal hp₂
  have hhy := eLpNorm_fourierCoeff_le (q := ENNReal.ofReal q) hp2 hf
  have hq0 : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr hpq.symm.pos).ne'
  have hsumm := summable_norm_fourierCoeff_rpow hpq hp₂ hf
  have hLHS : eLpNorm (fourierCoeff f) (ENNReal.ofReal q) Measure.count =
      ENNReal.ofReal ((∑' k : ℤ, ‖fourierCoeff f k‖ ^ q) ^ (1 / q)) := by
    rw [eLpNorm_count_eq_tsum hq0 ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hpq.symm.pos.le,
      ← ENNReal.ofReal_rpow_of_nonneg (tsum_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
        (one_div_nonneg.mpr hpq.symm.pos.le),
      ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) hsumm]
    congr 1
    exact tsum_congr fun k ↦ by
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hpq.symm.pos.le]
  rw [hLHS] at hhy
  have hle := ENNReal.toReal_mono hf.eLpNorm_lt_top.ne hhy
  rwa [ENNReal.toReal_ofReal (Real.rpow_nonneg
    (tsum_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _)] at hle

end Analysis

/-! ### Synthesis Hausdorff–Young inequality on `AddCircle T` -/

section Synthesis

variable {T : ℝ} [hT : Fact (0 < T)]

private def lpCountLinearIsometry :
    Lp ℂ 2 (Measure.count : Measure ℤ) →ₗᵢ[ℂ] lp (fun _ : ℤ ↦ ℂ) 2 where
  toFun c := ⟨⇑c, (memℓp_iff_eLpNorm_count_lt_top two_ne_zero).mpr (Lp.eLpNorm_lt_top c)⟩
  map_add' c₁ c₂ := lp.ext <| funext <| Measure.ae_count_iff.mp (Lp.coeFn_add c₁ c₂)
  map_smul' α c := lp.ext <| funext <| Measure.ae_count_iff.mp (Lp.coeFn_smul α c)
  norm_map' c := by
    let clp : lp (fun _ : ℤ ↦ ℂ) 2 :=
      ⟨⇑c, (memℓp_iff_eLpNorm_count_lt_top two_ne_zero).mpr (Lp.eLpNorm_lt_top c)⟩
    have heq : eLpNorm (⇑c) 2 Measure.count = ‖clp‖ₑ := lp.eLpNorm_count (E := ℂ) clp
    rw [Lp.norm_def, heq, toReal_eNorm]
    rfl

private def fourierSynthesisL2 :
    Lp ℂ 2 (Measure.count : Measure ℤ) →L[ℂ] Lp ℂ 2 (haarAddCircle (T := T)) :=
  ((fourierBasis (T := T)).repr.symm.toLinearIsometry.comp
    lpCountLinearIsometry).toContinuousLinearMap

private theorem fourierSynthesisL2_apply (c : Lp ℂ 2 (Measure.count : Measure ℤ)) :
    fourierSynthesisL2 (T := T) c =
      (fourierBasis (T := T)).repr.symm (lpCountLinearIsometry c) :=
  rfl

private theorem norm_fourierSynthesisL2_le :
    ‖fourierSynthesisL2 (T := T)‖ ≤ (1 : ℝ≥0) :=
  LinearIsometry.norm_toContinuousLinearMap_le _

omit hT in
/-- If `c : ℤ → ℂ` is summable, then the Fourier series `x ↦ ∑' k : ℤ, c k * fourier k x` defines
a continuous function on `AddCircle T`. -/
theorem continuous_tsum_fourier {c : ℤ → ℂ} (hc : Summable c) :
    Continuous fun x : AddCircle T ↦ ∑' k : ℤ, c k * fourier (T := T) k x :=
  continuous_tsum (fun k ↦ continuous_const.mul (fourier k).continuous) hc.norm fun k x ↦ by
    rw [norm_mul, show ‖fourier (T := T) k x‖ = 1 from Circle.norm_coe _, mul_one]

/-- If `c : ℤ → ℂ` is summable, then the pointwise Fourier series
`x ↦ ∑' k : ℤ, c k * fourier k x` belongs to `L^p(haarAddCircle)` for every `p : ℝ≥0∞`. -/
theorem memLp_tsum_fourier {c : ℤ → ℂ} (hc : Summable c) (p : ℝ≥0∞) :
    MemLp (fun x : AddCircle T ↦ ∑' k : ℤ, c k * fourier (T := T) k x) p
      (haarAddCircle (T := T)) :=
  (continuous_tsum_fourier hc).memLp_of_hasCompactSupport (.of_compactSpace _)

private theorem fourierBasis_repr_symm_ae_eq_tsum {c : lp (fun _ : ℤ ↦ ℂ) 2}
    (hc : Summable (⇑c)) :
    ((fourierBasis (T := T)).repr.symm c : AddCircle T → ℂ) =ᵐ[haarAddCircle (T := T)]
      fun x : AddCircle T ↦ ∑' k : ℤ, c k * fourier (T := T) k x := by
  set g : AddCircle T → ℂ := fun x ↦ ∑' k : ℤ, c k * fourier (T := T) k x
  have hg₂ : MemLp g 2 (haarAddCircle (T := T)) := memLp_tsum_fourier hc 2
  have hg_smul : g = fun x : AddCircle T ↦ ∑' k : ℤ, fourier (T := T) k x • c k := by
    funext x
    exact tsum_congr fun k ↦ by rw [smul_eq_mul, mul_comm]
  have hcoeff : fourierCoeff g = ⇑c := by
    rw [hg_smul]
    exact fourierCoeff_tsum_fourier_smul hc.norm
  have heq : (fourierBasis (T := T)).repr.symm c = hg₂.toLp g := by
    apply (fourierBasis (T := T)).repr.injective
    rw [LinearIsometryEquiv.apply_symm_apply]
    ext k
    rw [fourierBasis_repr, fourierCoeff_congr_ae hg₂.coeFn_toLp, hcoeff]
  rw [heq]
  exact hg₂.coeFn_toLp

private theorem eLpNorm_fourierSynthesisL2_top_le (c : Lp ℂ 2 (Measure.count : Measure ℤ))
    (hc : Integrable c Measure.count) :
    eLpNorm (fourierSynthesisL2 (T := T) c) ∞ (haarAddCircle (T := T)) ≤
      (1 : ℝ≥0) * eLpNorm c 1 Measure.count := by
  have hsum_norm : Summable fun k : ℤ ↦ ‖c k‖ := integrable_count_iff.mp hc
  have hsum : Summable (⇑c) := hsum_norm.of_norm
  have hae : (fourierSynthesisL2 (T := T) c : AddCircle T → ℂ) =ᵐ[haarAddCircle (T := T)]
      fun x : AddCircle T ↦ ∑' k : ℤ, c k * fourier (T := T) k x :=
    fourierBasis_repr_symm_ae_eq_tsum hsum
  rw [ENNReal.coe_one, one_mul, eLpNorm_congr_ae hae]
  refine (eLpNorm_le_of_ae_bound (C := ∑' k : ℤ, ‖c k‖)
      (continuous_tsum_fourier hsum).aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)).trans ?_
  · refine (norm_tsum_le_tsum_norm ?_).trans_eq (tsum_congr fun k ↦ ?_)
    · exact hsum_norm.congr fun k ↦ by
        rw [norm_mul, show ‖fourier (T := T) k x‖ = 1 from Circle.norm_coe _, mul_one]
    · rw [norm_mul, show ‖fourier (T := T) k x‖ = 1 from Circle.norm_coe _, mul_one]
  · simp only [ENNReal.toReal_top, inv_zero, ENNReal.rpow_zero, one_mul]
    rw [eLpNorm_one_eq_lintegral_eNorm .of_discrete, lintegral_count,
      ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) hsum_norm]
    exact le_of_eq (tsum_congr fun k ↦ ofReal_norm (c k))

/-- **Synthesis Hausdorff–Young inequality on `AddCircle T` (`L²` isometry form).** For Hölder
conjugate exponents `p', p : ℝ≥0∞` with `2 ≤ p` and every `c ∈ ℓ²(ℤ, ℂ)`, the synthesized
function `(fourierBasis (T := T)).repr.symm c` satisfies
`‖(fourierBasis (T := T)).repr.symm c‖_{L^p(haarAddCircle)} ≤ ‖c‖_{ℓ^{p'}(ℤ)}`. -/
theorem eLpNorm_fourierBasis_repr_symm_le {p' p : ℝ≥0∞} [p'.HolderConjugate p] (hp : 2 ≤ p)
    (c : lp (fun _ : ℤ ↦ ℂ) 2) :
    eLpNorm ((fourierBasis (T := T)).repr.symm c) p (haarAddCircle (T := T)) ≤
      eLpNorm (⇑c) p' Measure.count := by
  by_cases hcp' : MemLp (⇑c) p' Measure.count
  · have hc₂ : MemLp (⇑c) 2 Measure.count := by
      rw [memLp_iff, lp.eLpNorm_count (E := ℂ)]
      exact eNorm_lt_top
    let C := hc₂.toLp (⇑c)
    have hC_eq : (C : ℤ → ℂ) = ⇑c := funext (Measure.ae_count_iff.mp hc₂.coeFn_toLp)
    have hCp' : MemLp C p' Measure.count := by
      rwa [show (C : ℤ → ℂ) = ⇑c from hC_eq]
    have hsym : fourierSynthesisL2 (T := T) C = (fourierBasis (T := T)).repr.symm c := by
      rw [fourierSynthesisL2_apply]
      congr 1
      ext k
      exact congrFun hC_eq k
    have hRT := ContinuousLinearMap.eLpNorm_apply_le_rpow_mul_rpow_mul_eLpNorm
      (fourierSynthesisL2 (T := T)) eLpNorm_fourierSynthesisL2_top_le norm_fourierSynthesisL2_le
      hp C hCp'
    rw [NNReal.one_rpow, NNReal.one_rpow, mul_one, ENNReal.coe_one, one_mul, hsym, hC_eq] at hRT
    exact hRT
  · rw [memLp_iff, not_lt, top_le_iff] at hcp'
    rw [hcp']
    exact le_top

/-- For real Hölder conjugate exponents `1 < p' ≤ 2 ≤ p < ∞` and `c : ℤ → ℂ` with
`Summable (fun k ↦ ‖c k‖ ^ p')`, we have `c ∈ ℓ²(ℤ)` and the `L²` Fourier synthesis of `c` belongs
to `L^p(haarAddCircle)`. -/
theorem memLp_fourierBasis_repr_symm {p' p : ℝ} (hpq : p'.HolderConjugate p) (hp : 2 ≤ p)
    {c : ℤ → ℂ} (hc : Summable fun k : ℤ ↦ ‖c k‖ ^ p') :
    ∃ hc₂ : Memℓp c 2,
      MemLp ((fourierBasis (T := T)).repr.symm ⟨c, hc₂⟩) (ENNReal.ofReal p)
        (haarAddCircle (T := T)) := by
  let _ : (ENNReal.ofReal p').HolderConjugate (ENNReal.ofReal p) :=
    ennreal_holderConjugate_ofReal hpq
  have hp'_le_two : p' ≤ 2 := le_two_of_holderConjugate_real hpq hp
  have hmem_p' : Memℓp c (ENNReal.ofReal p') :=
    (memℓp_gen_iff (by simpa [ENNReal.toReal_ofReal hpq.pos.le] using hpq.pos)).mpr
      (by simpa [ENNReal.toReal_ofReal hpq.pos.le] using hc)
  have hc₂ : Memℓp c 2 :=
    hmem_p'.of_exponent_ge (by simpa using ENNReal.ofReal_le_ofReal hp'_le_two)
  refine ⟨hc₂, memLp_iff.mpr ?_⟩
  have hp2 : (2 : ℝ≥0∞) ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal hp
  have hlt : eLpNorm c (ENNReal.ofReal p') Measure.count < ∞ :=
    (memℓp_iff_eLpNorm_count_lt_top (ENNReal.ofReal_pos.mpr hpq.pos).ne').mp hmem_p'
  exact (eLpNorm_fourierBasis_repr_symm_le (p' := ENNReal.ofReal p') hp2 ⟨c, hc₂⟩).trans_lt hlt

/-- **Synthesis Hausdorff–Young inequality for summable Fourier series on `AddCircle T`.** For
real Hölder conjugate exponents `1 < p' ≤ 2 ≤ p < ∞` and any summable sequence `c : ℤ → ℂ`,
`‖x ↦ ∑' k : ℤ, c k * fourier k x‖_{L^p(haarAddCircle)} ≤ (∑' k : ℤ, ‖c k‖ ^ p') ^ (1 / p')`. -/
theorem eLpNorm_tsum_fourier_le {p' p : ℝ} (hpq : p'.HolderConjugate p) (hp : 2 ≤ p)
    {c : ℤ → ℂ} (hc : Summable c) :
    eLpNorm (fun x : AddCircle T ↦ ∑' k : ℤ, c k * fourier (T := T) k x) (ENNReal.ofReal p)
      (haarAddCircle (T := T)) ≤ ENNReal.ofReal ((∑' k : ℤ, ‖c k‖ ^ p') ^ (1 / p')) := by
  let _ : (ENNReal.ofReal p').HolderConjugate (ENNReal.ofReal p) :=
    ennreal_holderConjugate_ofReal hpq
  have hc₂ : Memℓp c 2 := memℓp_of_summable hc one_le_two
  have hp1' : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p' := by
    simpa using ENNReal.ofReal_le_ofReal hpq.lt.le
  have hmem_p' : Memℓp c (ENNReal.ofReal p') := memℓp_of_summable hc hp1'
  have hsumm_p' : Summable fun k : ℤ ↦ ‖c k‖ ^ p' := by
    have h := (memℓp_gen_iff (by rw [ENNReal.toReal_ofReal hpq.pos.le]; exact hpq.pos)).mp hmem_p'
    simpa [ENNReal.toReal_ofReal hpq.pos.le] using h
  have hp2 : (2 : ℝ≥0∞) ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal hp
  have hae := fourierBasis_repr_symm_ae_eq_tsum (T := T) (c := ⟨c, hc₂⟩) hc
  rw [← eLpNorm_congr_ae hae]
  refine (eLpNorm_fourierBasis_repr_symm_le (p' := ENNReal.ofReal p') hp2 ⟨c, hc₂⟩).trans_eq ?_
  change eLpNorm c (ENNReal.ofReal p') Measure.count = _
  have hp'0 : ENNReal.ofReal p' ≠ 0 := (ENNReal.ofReal_pos.mpr hpq.pos).ne'
  rw [eLpNorm_count_eq_tsum hp'0 ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hpq.pos.le,
    ← ENNReal.ofReal_rpow_of_nonneg (tsum_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
      (one_div_nonneg.mpr hpq.pos.le),
    ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) hsumm_p']
  congr 1
  exact tsum_congr fun k ↦ by
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hpq.pos.le]

/-- **Synthesis Hausdorff–Young inequality for finite trigonometric sums on `AddCircle T`.** For
real Hölder conjugate exponents `1 < p' ≤ 2 ≤ p < ∞`, any finite frequency set `s : Finset ℤ`, and
any coefficients `c : ℤ → ℂ`,
`‖x ↦ ∑ k ∈ s, c k * fourier k x‖_{L^p(haarAddCircle)} ≤ (∑ k ∈ s, ‖c k‖ ^ p') ^ (1 / p')`. -/
theorem eLpNorm_sum_fourier_le {p' p : ℝ} (hpq : p'.HolderConjugate p) (hp : 2 ≤ p)
    (s : Finset ℤ) (c : ℤ → ℂ) :
    eLpNorm (fun x : AddCircle T ↦ ∑ k ∈ s, c k * fourier (T := T) k x) (ENNReal.ofReal p)
      (haarAddCircle (T := T)) ≤ ENNReal.ofReal ((∑ k ∈ s, ‖c k‖ ^ p') ^ (1 / p')) := by
  classical
  let c' : ℤ → ℂ := fun k ↦ if k ∈ s then c k else 0
  have hc'_zero : ∀ k ∉ s, c' k = 0 := fun k hk ↦
    ite_eq_right_iff.mpr fun hks ↦ False.elim (hk hks)
  have hc' : Summable c' := summable_of_ne_finset_zero hc'_zero
  have hfn : (fun x : AddCircle T ↦ ∑ k ∈ s, c k * fourier (T := T) k x) =
      fun x : AddCircle T ↦ ∑' k : ℤ, c' k * fourier (T := T) k x := by
    funext x
    rw [tsum_eq_sum fun k hk ↦ by rw [hc'_zero k hk, zero_mul]]
    exact Finset.sum_congr rfl fun k hk ↦ by simp [c', hk]
  have hsum_rhs : ∑' k : ℤ, ‖c' k‖ ^ p' = ∑ k ∈ s, ‖c k‖ ^ p' := by
    rw [tsum_eq_sum fun k hk ↦ by rw [hc'_zero k hk, norm_zero, Real.zero_rpow hpq.pos.ne']]
    exact Finset.sum_congr rfl fun k hk ↦ by simp [c', hk]
  rw [hfn, ← hsum_rhs]
  exact eLpNorm_tsum_fourier_le hpq hp hc'

end Synthesis

/-! ### Real-interval transfers on `(a, a + T)` and `(-π, π)` -/

section RealInterval

/-- For any period `T > 0`, interval basepoint `a : ℝ`, exponent `p : ℝ≥0∞`, and summable
coefficients `c : ℤ → ℂ`, the lifted Fourier series `θ ↦ ∑' k : ℤ, c k * fourier k θ` belongs to
`L^p` on `Set.Ioo a (a + T)` with respect to Lebesgue measure. -/
theorem memLp_tsum_exp_Ioo {T : ℝ} [hT : Fact (0 < T)] (a : ℝ) {c : ℤ → ℂ} (hc : Summable c)
    (p : ℝ≥0∞) :
    MemLp (fun θ : ℝ ↦ ∑' k : ℤ, c k * fourier (T := T) k (θ : AddCircle T)) p
      (volume.restrict (Ioo a (a + T))) := by
  rw [restrict_Ioo_eq_restrict_Ioc]
  have hmem_vol : MemLp (fun x : AddCircle T ↦ ∑' k : ℤ, c k * fourier (T := T) k x) p volume :=
    (memLp_haarAddCircle_iff (T := T)).mp (memLp_tsum_fourier hc p)
  exact hmem_vol.comp_measurePreserving (AddCircle.measurePreserving_mk T a)

/-- **Synthesis Hausdorff–Young inequality on `(a, a + T)`.** For real Hölder conjugate exponents
`1 < p' ≤ 2 ≤ p < ∞`, period `T > 0`, `a : ℝ`, and summable `c : ℤ → ℂ`,
`‖θ ↦ ∑' k : ℤ, c k * fourier k θ‖_{L^p(Ioo a (a + T))} ≤ T ^ (1 / p) * ‖c‖_{ℓ^{p'}(ℤ)}`. -/
theorem eLpNorm_tsum_exp_Ioo_le {T : ℝ} [hT : Fact (0 < T)] {p' p : ℝ}
    (hpq : p'.HolderConjugate p) (hp : 2 ≤ p) (a : ℝ) {c : ℤ → ℂ} (hc : Summable c) :
    eLpNorm (fun θ : ℝ ↦ ∑' k : ℤ, c k * fourier (T := T) k (θ : AddCircle T))
      (ENNReal.ofReal p) (volume.restrict (Ioo a (a + T))) ≤
      ENNReal.ofReal (T ^ (1 / p) * (∑' k : ℤ, ‖c k‖ ^ p') ^ (1 / p')) := by
  have hg_cont : Continuous fun x : AddCircle T ↦ ∑' k : ℤ, c k * fourier (T := T) k x :=
    continuous_tsum_fourier hc
  rw [restrict_Ioo_eq_restrict_Ioc]
  have hcomp := eLpNorm_comp_measurePreserving (p := ENNReal.ofReal p)
    hg_cont.aestronglyMeasurable (AddCircle.measurePreserving_mk T a)
  change eLpNorm ((fun x : AddCircle T ↦ ∑' k : ℤ, c k * fourier (T := T) k x) ∘
    ((↑) : ℝ → AddCircle T)) (ENNReal.ofReal p) (volume.restrict (Ioc a (a + T))) ≤ _
  rw [hcomp, AddCircle.volume_eq_smul_haarAddCircle,
    eLpNorm_smul_measure_of_ne_zero (ENNReal.ofReal_pos.mpr hT.out).ne', smul_eq_mul,
    ENNReal.ofReal_mul (Real.rpow_nonneg hT.out.le _)]
  have hexp : (1 / ENNReal.ofReal p).toReal = 1 / p := by
    rw [one_div, ENNReal.toReal_inv, ENNReal.toReal_ofReal hpq.symm.pos.le, one_div]
  rw [hexp, ← ENNReal.ofReal_rpow_of_pos hT.out]
  have hhy := eLpNorm_tsum_fourier_le (T := T) hpq hp hc
  gcongr

private theorem fourier_two_pi_coe_apply (k : ℤ) (θ : ℝ) :
    fourier (T := 2 * Real.pi) k (θ : AddCircle (2 * Real.pi)) =
      Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I) := by
  rw [fourier_coe_apply]
  congr 1
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast
  field_simp [hpi]

/-- For summable `c : ℤ → ℂ` and any `p : ℝ≥0∞`, the `2π`-periodic exponential series
`θ ↦ ∑' k : ℤ, c k * Complex.exp (k * θ * I)` belongs to `L^p((-π, π))`. -/
theorem memLp_tsum_cexp_Ioo_neg_pi_pi {c : ℤ → ℂ} (hc : Summable c) (p : ℝ≥0∞) :
    MemLp (fun θ : ℝ ↦ ∑' k : ℤ, c k * Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I)) p
      (volume.restrict (Ioo (-Real.pi) Real.pi)) := by
  let _ : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  have h := memLp_tsum_exp_Ioo (T := 2 * Real.pi) (-Real.pi) hc p
  have hIoo : -Real.pi + 2 * Real.pi = Real.pi := by ring
  rw [hIoo] at h
  exact h.ae_eq (ae_of_all _ fun θ ↦ tsum_congr fun k ↦ by rw [fourier_two_pi_coe_apply])

/-- **Synthesis Hausdorff–Young inequality for `2π`-periodic exponential series on `(-π, π)`.**
For real Hölder conjugate exponents `1 < p' ≤ 2 ≤ p < ∞` and summable `c : ℤ → ℂ`,
`‖θ ↦ ∑' k : ℤ, c k * exp(k θ i)‖_{L^p((-π, π))} ≤ (2π) ^ (1 / p) * ‖c‖_{ℓ^{p'}(ℤ)}`. -/
theorem eLpNorm_tsum_cexp_Ioo_neg_pi_pi_le {p' p : ℝ} (hpq : p'.HolderConjugate p) (hp : 2 ≤ p)
    {c : ℤ → ℂ} (hc : Summable c) :
    eLpNorm (fun θ : ℝ ↦ ∑' k : ℤ, c k * Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I))
      (ENNReal.ofReal p) (volume.restrict (Ioo (-Real.pi) Real.pi)) ≤
      ENNReal.ofReal ((2 * Real.pi) ^ (1 / p) * (∑' k : ℤ, ‖c k‖ ^ p') ^ (1 / p')) := by
  let _ : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  have h := eLpNorm_tsum_exp_Ioo_le (T := 2 * Real.pi) hpq hp (-Real.pi) hc
  have hIoo : -Real.pi + 2 * Real.pi = Real.pi := by ring
  rw [hIoo] at h
  have hfn : (fun θ : ℝ ↦ ∑' k : ℤ, c k * Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I)) =
      fun θ : ℝ ↦ ∑' k : ℤ, c k * fourier (T := 2 * Real.pi) k (θ : AddCircle (2 * Real.pi)) :=
    funext fun θ ↦ tsum_congr fun k ↦ by rw [fourier_two_pi_coe_apply]
  rwa [hfn]

end RealInterval

/-! ### Sharpness at single Fourier modes -/

section Sharpness

variable {T : ℝ} [hT : Fact (0 < T)]

/-- Sharpness of the analysis Hausdorff–Young inequality: every pure Fourier character `fourier n`
attains exact equality `‖fourierCoeff (fourier n)‖_{ℓ^q(ℤ)} = ‖fourier n‖_{L^p(haarAddCircle)} = 1`
for all nonzero exponents `p, q : ℝ≥0∞`. -/
theorem eLpNorm_fourierCoeff_fourier_eq {p q : ℝ≥0∞} (hp0 : p ≠ 0) (hq0 : q ≠ 0) (n : ℤ) :
    eLpNorm (fourierCoeff (T := T) (fourier n)) q Measure.count =
      eLpNorm (fourier (T := T) n) p (haarAddCircle (T := T)) ∧
      eLpNorm (fourier (T := T) n) p (haarAddCircle (T := T)) = 1 := by
  have hRHS : eLpNorm (fourier (T := T) n) p (haarAddCircle (T := T)) = 1 := by
    calc
      eLpNorm (fourier (T := T) n) p (haarAddCircle (T := T))
        = eLpNorm (fun x : AddCircle T ↦ ‖fourier (T := T) n x‖) p (haarAddCircle (T := T)) :=
          (eLpNorm_norm (fourier (T := T) n) (fourier n).continuous.aestronglyMeasurable).symm
      _ = eLpNorm (fun _ : AddCircle T ↦ (1 : ℝ)) p (haarAddCircle (T := T)) := by
          congr 1; funext x; exact Circle.norm_coe _
      _ = 1 := by
          have hc := eLpNorm_const (μ := haarAddCircle (T := T)) (1 : ℝ) hp0
            (IsProbabilityMeasure.ne_zero (haarAddCircle (T := T)))
          simpa using hc
  have hLHS : eLpNorm (fourierCoeff (T := T) (fourier n)) q Measure.count = 1 := by
    rw [fourierCoeff_fourier]
    rcases eq_or_ne q ∞ with rfl | hq_top
    · rw [eLpNorm_count_top]
      refine le_antisymm (iSup_le fun k ↦ ?_) ?_
      · by_cases hk : k = n <;> simp [hk]
      · exact le_iSup_of_le n (by simp)
    · have hpos : 0 < q.toReal := ENNReal.toReal_pos hq0 hq_top
      rw [eLpNorm_count_eq_tsum hq0 hq_top,
        tsum_eq_single n fun k hk ↦ by simp [hk, ENNReal.zero_rpow_of_pos hpos]]
      simp
  exact ⟨hLHS.trans hRHS.symm, hRHS⟩

/-- Sharpness of the synthesis Hausdorff–Young inequality: for Hölder conjugate real exponents
`1 < p' ≤ 2 ≤ p < ∞` and any frequency `n : ℤ`, the single-mode sequence `c = Pi.single n 1`
attains exact equality in `eLpNorm_tsum_fourier_le`, with both sides equal to `1`. -/
theorem eLpNorm_tsum_fourier_single_eq {p' p : ℝ} (hpq : p'.HolderConjugate p) (n : ℤ) :
    eLpNorm (fun x : AddCircle T ↦
        ∑' k : ℤ, (Pi.single n (1 : ℂ) : ℤ → ℂ) k * fourier (T := T) k x)
      (ENNReal.ofReal p) (haarAddCircle (T := T)) =
      ENNReal.ofReal ((∑' k : ℤ, ‖(Pi.single n (1 : ℂ) : ℤ → ℂ) k‖ ^ p') ^ (1 / p')) ∧
      ENNReal.ofReal ((∑' k : ℤ, ‖(Pi.single n (1 : ℂ) : ℤ → ℂ) k‖ ^ p') ^ (1 / p')) = 1 := by
  have hfn : (fun x : AddCircle T ↦
      ∑' k : ℤ, (Pi.single n (1 : ℂ) : ℤ → ℂ) k * fourier (T := T) k x) =
      fourier (T := T) n := by
    funext x
    rw [tsum_eq_single n fun k hk ↦ by simp [hk], Pi.single_eq_same, one_mul]
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hpq.symm.pos).ne'
  have hLHS : eLpNorm (fourier (T := T) n) (ENNReal.ofReal p) (haarAddCircle (T := T)) = 1 :=
    (eLpNorm_fourierCoeff_fourier_eq (T := T) hp0 one_ne_zero n).2
  have hRHS : ENNReal.ofReal ((∑' k : ℤ,
      ‖(Pi.single n (1 : ℂ) : ℤ → ℂ) k‖ ^ p') ^ (1 / p')) = 1 := by
    rw [tsum_eq_single n fun k hk ↦ by simp [hk, Real.zero_rpow hpq.pos.ne']]
    simp
  rw [hfn]
  exact ⟨hLHS.trans hRHS.symm, hRHS⟩

end Sharpness

end MeasureTheory
