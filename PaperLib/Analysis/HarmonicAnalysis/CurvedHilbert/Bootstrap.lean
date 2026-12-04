module

public import PaperLib.Analysis.HarmonicAnalysis.CurvedHilbert.AnisotropicLittlewoodPaley
public import PaperLib.Analysis.HarmonicAnalysis.CurvedHilbert.AnisotropicSquareFunction
public import PaperLib.Analysis.HarmonicAnalysis.CurvedHilbert.Basic
public import PaperLib.Analysis.HarmonicAnalysis.CurvedHilbert.DyadicMultiplier
public import PaperLib.Analysis.HarmonicAnalysis.CurvedHilbert.OscillatoryDecay
public import PaperLib.Analysis.HarmonicAnalysis.CurvedHilbert.RieszThorinVector

import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Function.Lp.Duality

/-!
# Duoandikoetxea–Rubio de Francia Bootstrap for Curved Maximal and Dyadic Operators

This module completes the Duoandikoetxea–Rubio de Francia (1986) bootstrap for homogeneous power
curves in $\mathbb{R}^d$ with exponents $\alpha_i > 1$, proving under standard Lean axioms:

1. Full $L^p$ boundedness ($1 < p \le 2$) of the curved dyadic maximal operator
   `curvedDyadicMaximal γ` (`PaperLib.MeasureTheory.exists_eLpNorm_curvedDyadicMaximal_le`) by
   bootstrapping from the $L^2$ base case using vector-valued Riesz–Thorin interpolation and
   anisotropic Littlewood–Paley square-function bounds.
2. Uniform $L^q$ boundedness ($1 < q < \infty$) of finite dyadic sums of `curvedDyadicOp γ k`
   (`PaperLib.MeasureTheory.exists_eLpNorm_sum_curvedDyadicOp_le`) via the double Littlewood–Paley
   decomposition, $L^r$ duality against the vector-valued maximal bound, and scalar Riesz–Thorin
   interpolation.

## Main declarations

* `PaperLib.MeasureTheory.exists_eLpNorm_curvedDyadicMaximal_le`: $L^p$ boundedness of
  `curvedDyadicMaximal γ` for $1 < p \le 2$ when $\alpha_i > 1$.
* `PaperLib.MeasureTheory.exists_eLpNorm_sum_curvedDyadicOp_le`: uniform $L^q$ boundedness of
  $\sum_{k \in F} T_k f$ for $1 < q < \infty$ when $\alpha_i > 1$.
-/

public section
noncomputable section

open Filter Finset Function MeasureTheory Set Topology
open scoped BigOperators ENNReal NNReal Real SchwartzMap

namespace PaperLib.MeasureTheory

/-! ### 1. Shared Analytic, Measure-Theoretic, and $L^2$-Operator Helpers -/
section Helpers

private abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

private abbrev dyadicShellSet (k : ℤ) : Set ℝ :=
  {t : ℝ | (2 : ℝ) ^ k ≤ |t| ∧ |t| < (2 : ℝ) ^ (k + 1)}

private lemma measurableSet_dyadicShellSet (k : ℤ) : MeasurableSet (dyadicShellSet k) :=
  (isClosed_le continuous_const continuous_abs).measurableSet.inter
    (isOpen_lt continuous_abs continuous_const).measurableSet

private lemma volume_dyadicShellSet_lt_top (k : ℤ) : volume (dyadicShellSet k) < ∞ :=
  lt_of_le_of_lt (measure_mono fun _ ht ↦ abs_lt.mp ht.2) measure_Ioo_lt_top

private lemma eNorm_ofReal_complex {r : ℝ} (hr : 0 ≤ r) : ‖(r : ℂ)‖ₑ = ENNReal.ofReal r := by
  change (‖(r : ℂ)‖₊ : ℝ≥0∞) = ENNReal.ofReal r
  rw [Complex.nnNorm_real, ← Real.eNorm_eq_ofReal hr]; rfl

private lemma ennreal_holderConjugate_ofReal {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hpq : p.HolderConjugate q) : (ENNReal.ofReal p).HolderConjugate (ENNReal.ofReal q) := by
  refine ⟨?_⟩
  rw [← ENNReal.ofReal_inv_of_pos hp, ← ENNReal.ofReal_inv_of_pos hq,
    ← ENNReal.ofReal_add (inv_nonneg.mpr hp.le) (inv_nonneg.mpr hq.le),
    hpq.inv_add_inv_eq_one, ENNReal.ofReal_one, inv_one]

private lemma iSup_rpow_eq_rpow_iSup {ι : Type*} (a : ι → ℝ≥0∞) {p : ℝ} (hp : 0 < p) :
    (⨆ i, a i) ^ p = ⨆ i, (a i) ^ p := by
  refine le_antisymm ?_ (iSup_le fun i ↦ ENNReal.rpow_le_rpow (le_iSup a i) hp.le)
  have hle : (⨆ i, a i) ≤ (⨆ i, (a i) ^ p) ^ p⁻¹ := iSup_le fun i ↦ by
    have h1 := ENNReal.rpow_le_rpow (le_iSup (fun j ↦ (a j) ^ p) i) (inv_pos.mpr hp).le
    rwa [← ENNReal.rpow_mul, mul_inv_cancel₀ hp.ne', ENNReal.rpow_one] at h1
  calc (⨆ i, a i) ^ p ≤ ((⨆ i, (a i) ^ p) ^ p⁻¹) ^ p := ENNReal.rpow_le_rpow hle hp.le
    _ = ⨆ i, (a i) ^ p := by rw [← ENNReal.rpow_mul, inv_mul_cancel₀ hp.ne', ENNReal.rpow_one]

private lemma sum_two_rpow_neg_abs_le {r : ℝ} (hr : 0 < r) (F : Finset ℤ) :
    ∑ j ∈ F, (2 : ℝ) ^ (-r * |(j : ℝ)|) ≤ 2 / (1 - (2 : ℝ) ^ (-r)) := by
  let q : ℝ := (2 : ℝ) ^ (-r)
  have hq_nn : 0 ≤ q := by positivity
  have hq_lt : q < 1 := by
    dsimp [q]; rw [Real.rpow_neg zero_le_two]
    exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow one_lt_two hr)
  have h1q : 0 < 1 - q := sub_pos.mpr hq_lt
  have hgeom : ∀ S : Finset ℕ, ∑ n ∈ S, q ^ n ≤ 1 / (1 - q) := fun S ↦ by
    rcases S.eq_empty_or_nonempty with rfl | hne
    · simp only [Finset.sum_empty]; exact div_nonneg zero_le_one h1q.le
    · let M := S.max' hne + 1
      calc ∑ n ∈ S, q ^ n ≤ ∑ n ∈ Finset.range M, q ^ n :=
            Finset.sum_le_sum_of_subset_of_nonneg (fun n hn ↦ Finset.mem_range.mpr
              (Nat.lt_succ_of_le (Finset.le_max' S n hn))) fun _ _ _ ↦ pow_nonneg hq_nn _
        _ = (1 - q ^ M) / (1 - q) := by
            rw [geom_sum_eq hq_lt.ne M, ← neg_sub 1 (q ^ M), ← neg_sub 1 q, neg_div_neg_eq]
        _ ≤ 1 / (1 - q) := div_le_div_of_nonneg_right (by linarith [pow_nonneg hq_nn M]) h1q.le
  have hside : ∀ (P : ℤ → Prop) [DecidablePred P],
      (∀ a ∈ F, P a → ∀ b ∈ F, P b → a.natAbs = b.natAbs → a = b) →
      ∑ j ∈ F.filter P, (2 : ℝ) ^ (-r * |(j : ℝ)|) ≤ 1 / (1 - q) := fun P _ hinj ↦ by
    refine (Eq.trans ?_ (Finset.sum_image (s := F.filter P) (f := fun n ↦ q ^ n) (g := Int.natAbs)
      (fun a ha b hb hab ↦ hinj a (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp ha).2
        b (Finset.mem_filter.mp hb).1 (Finset.mem_filter.mp hb).2 hab)).symm).le.trans (hgeom _)
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [show |(j : ℝ)| = (j.natAbs : ℝ) by rw [← Int.cast_abs, ← Int.natCast_natAbs,
        Int.cast_natCast]]
      dsimp [q]; rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]
  rw [← Finset.sum_filter_add_sum_filter_not F (fun j ↦ (0 : ℤ) ≤ j)]
  exact (add_le_add (hside _ fun _ _ ha _ _ hb h ↦ by omega)
    (hside _ fun _ _ ha _ _ hb h ↦ by omega)).trans_eq (by dsimp [q]; ring)

private lemma eLpNorm_le_of_ae_tendsto {α F : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup F] {u : ℕ → α → F} {v : α → F} {p : ℝ} (hp : 0 < p)
    (hu : ∀ n, AEStronglyMeasurable (u n) μ) (hv : AEStronglyMeasurable v μ)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun n ↦ u n x) atTop (𝓝 (v x)))
    {C : ℝ≥0∞} (hbd : ∀ n, eLpNorm (u n) (ENNReal.ofReal p) μ ≤ C) :
    eLpNorm v (ENNReal.ofReal p) μ ≤ C := by
  have hp_ne0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 ENNReal.ofReal_ne_top hv,
    ENNReal.toReal_ofReal hp.le]
  have hlim_pow : ∀ᵐ x ∂μ, liminf (fun n ↦ ‖u n x‖ₑ ^ p) atTop = ‖v x‖ₑ ^ p := by
    filter_upwards [hlim] with x hx
    exact (((ENNReal.continuous_rpow_const.tendsto ‖v x‖ₑ).comp
      ((continuous_eNorm.tendsto (v x)).comp hx)).liminf_eq)
  have hfatou : ∫⁻ x, ‖v x‖ₑ ^ p ∂μ ≤ liminf (fun n ↦ ∫⁻ x, ‖u n x‖ₑ ^ p ∂μ) atTop := by
    rw [← lintegral_congr_ae hlim_pow]
    exact lintegral_liminf_le' fun n ↦ (hu n).eNorm.pow_const p
  have hbd_pow : ∀ n, ∫⁻ x, ‖u n x‖ₑ ^ p ∂μ ≤ C ^ p := fun n ↦ by
    have h1 := hbd n
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 ENNReal.ofReal_ne_top (hu n),
      ENNReal.toReal_ofReal hp.le] at h1
    have h2 := ENNReal.rpow_le_rpow h1 hp.le
    rwa [← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one] at h2
  have hle : ∫⁻ x, ‖v x‖ₑ ^ p ∂μ ≤ C ^ p :=
    hfatou.trans (liminf_le_of_frequently_le' (Frequently.of_forall hbd_pow))
  calc (∫⁻ x, ‖v x‖ₑ ^ p ∂μ) ^ (1 / p)
      ≤ (C ^ p) ^ (1 / p) := ENNReal.rpow_le_rpow hle (one_div_nonneg.mpr hp.le)
    _ = C := by rw [← ENNReal.rpow_mul, mul_one_div_cancel hp.ne', ENNReal.rpow_one]

private lemma aestronglyMeasurable_toLp_finset {d : ℕ} {F : Finset ℤ}
    (u : ℤ → E d → ℂ) (hu : ∀ k ∈ F, AEStronglyMeasurable (u k) volume) :
    AEStronglyMeasurable (fun x ↦ WithLp.toLp 2 (fun k : F ↦ u k.1 x)) volume := by
  rw [show (fun x ↦ WithLp.toLp 2 (fun k : F ↦ u k.1 x)) =
      fun x ↦ ∑ k : F, u k.1 x • EuclideanSpace.single k (1 : ℂ) by
    ext x j; simp [Pi.single_apply]]
  exact Finset.aestronglyMeasurable_fun_sum Finset.univ fun k _ ↦ (hu k.1 k.2).smul_const _

private lemma eLpNorm_sq_sum_eq_toLp {d : ℕ} {F : Finset ℤ} (p : ℝ≥0∞)
    (u : ℤ → E d → ℂ) (hu : ∀ k ∈ F, AEStronglyMeasurable (u k) volume) :
    eLpNorm (fun x ↦ (∑ k ∈ F, ‖u k x‖ ^ 2) ^ (1 / 2 : ℝ)) p volume =
      eLpNorm (fun x ↦ WithLp.toLp 2 (fun k : F ↦ u k.1 x)) p volume := by
  refine eLpNorm_congr_eNorm_ae
    ((continuous_id.rpow_const (fun _ ↦ Or.inr (by norm_num))).comp_aestronglyMeasurable
      (Finset.aestronglyMeasurable_fun_sum F fun k hk ↦ (hu k hk).norm.pow 2))
    (aestronglyMeasurable_toLp_finset u hu) (Eventually.of_forall fun x ↦ ?_)
  have hn : ‖WithLp.toLp 2 (fun k : F ↦ u k.1 x)‖ = (∑ k ∈ F, ‖u k x‖ ^ 2) ^ (1 / 2 : ℝ) := by
    rw [PiLp.norm_eq_of_L2, Real.sqrt_eq_rpow]
    congr 1; exact Finset.sum_attach F (fun k ↦ ‖u k x‖ ^ 2)
  rw [← hn, ← ofReal_norm, ← ofReal_norm, Real.norm_of_nonneg (norm_nonneg _)]

private lemma aestronglyMeasurable_anisotropicLP {d : ℕ} (α : Fin d → ℝ) (j : ℤ)
    {f : E d → ℂ} (hf : AEStronglyMeasurable f volume) :
    AEStronglyMeasurable (anisotropicLP α j f) volume := by
  rw [anisotropicLP_def]
  exact (aestronglyMeasurable_anisotropicGaussianConv α j hf).sub
    (aestronglyMeasurable_anisotropicGaussianConv α (j + 1) hf)

private lemma measurePreserving_sub_curve_prod {d : ℕ} {γ : ℝ → E d} (hγ : Measurable γ)
    (ν : Measure ℝ) [SFinite ν] :
    MeasurePreserving (fun p : E d × ℝ ↦ (p.1 - γ p.2, p.2)) (volume.prod ν) (volume.prod ν) := by
  have hm : Measurable (fun p : E d × ℝ ↦ (p.1 - γ p.2, p.2)) :=
    (measurable_fst.sub (hγ.comp measurable_snd)).prodMk measurable_snd
  refine ⟨hm, Measure.ext_of_lintegral _ fun f hf ↦ ?_⟩
  rw [lintegral_map hf hm,
    lintegral_prod_symm (fun a ↦ f (a.1 - γ a.2, a.2)) (hf.comp hm).aemeasurable,
    lintegral_prod_symm f hf.aemeasurable]
  exact lintegral_congr fun t ↦ by
    simpa only [sub_eq_add_neg] using lintegral_add_right_eq_self (fun x : E d ↦ f (x, t)) (-γ t)

private lemma ae_integrableOn_dyadicShell_of_memLp_two {d : ℕ} {γ : ℝ → E d} (hγ : Measurable γ)
    (k : ℤ) {f : E d → ℂ} (hf : MemLp f 2 volume) :
    ∀ᵐ x ∂volume,
      IntegrableOn (fun t : ℝ ↦ f (x - γ t) / (t : ℂ)) (dyadicShellSet k) volume ∧
      IntegrableOn (fun t : ℝ ↦ f (x - γ t) / ((|t| : ℝ) : ℂ)) (dyadicShellSet k) volume := by
  set ν : Measure ℝ := volume.restrict (dyadicShellSet k)
  have hfin : IsFiniteMeasure ν := ⟨by simp [ν, volume_dyadicShellSet_lt_top k]⟩
  have hmp := measurePreserving_sub_curve_prod hγ ν
  let f₀ : E d → ℂ := hf.aestronglyMeasurable.mk f
  have hf₀_sm : StronglyMeasurable f₀ := hf.aestronglyMeasurable.stronglyMeasurable_mk
  have hff₀ : f =ᵐ[volume] f₀ := hf.aestronglyMeasurable.ae_eq_mk
  have hf₀_meas : Measurable (fun p : E d × ℝ ↦ ‖f₀ p.1‖ₑ ^ (2 : ℝ)) :=
    (hf₀_sm.measurable.comp measurable_fst).eNorm.pow_const 2
  have hcomp_sm : StronglyMeasurable (fun p : E d × ℝ ↦ f₀ (p.1 - γ p.2)) :=
    hf₀_sm.comp_measurable (measurable_fst.sub (hγ.comp measurable_snd))
  have hint_sq : ∫⁻ p : E d × ℝ, ‖f₀ (p.1 - γ p.2)‖ₑ ^ (2 : ℝ) ∂(volume.prod ν) < ∞ := by
    have h0 : ∫⁻ p : E d × ℝ, ‖f₀ (p.1 - γ p.2)‖ₑ ^ (2 : ℝ) ∂(volume.prod ν) =
        ∫⁻ p : E d × ℝ, ‖f₀ p.1‖ₑ ^ (2 : ℝ) ∂(volume.prod ν) :=
      hmp.lintegral_comp hf₀_meas
    rw [h0, lintegral_prod _ hf₀_meas.aemeasurable]
    have hconst : (fun x : E d ↦ ∫⁻ _ : ℝ, ‖f₀ x‖ₑ ^ (2 : ℝ) ∂ν) =
        fun x : E d ↦ ‖f₀ x‖ₑ ^ (2 : ℝ) * ν univ :=
      funext fun x ↦ lintegral_const _
    rw [hconst, lintegral_mul_const _ (hf₀_sm.measurable.eNorm.pow_const 2)]
    have h2 : ∫⁻ x : E d, ‖f₀ x‖ₑ ^ (2 : ℝ) < ∞ := by
      have hlt : eLpNorm f₀ 2 volume < ∞ := by
        rw [← eLpNorm_congr_ae hff₀]; exact hf.eLpNorm_lt_top
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
        hf₀_sm.aestronglyMeasurable, ENNReal.toReal_ofNat] at hlt
      have hsq := ENNReal.rpow_lt_top_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) hlt.ne
      rwa [← ENNReal.rpow_mul, show (1 / (2 : ℝ)) * 2 = 1 by norm_num, ENNReal.rpow_one] at hsq
    exact ENNReal.mul_lt_top h2 (measure_lt_top ν univ)
  rw [lintegral_prod _ (hcomp_sm.measurable.eNorm.pow_const 2).aemeasurable] at hint_sq
  have hae_fin : ∀ᵐ x ∂volume, ∫⁻ t : ℝ, ‖f₀ (x - γ t)‖ₑ ^ (2 : ℝ) ∂ν < ∞ :=
    ae_lt_top' (AEMeasurable.lintegral_prod_right'
      (hcomp_sm.measurable.eNorm.pow_const 2).aemeasurable) hint_sq.ne
  have hae_eq : ∀ᵐ x ∂volume, ∀ᵐ t ∂ν, f (x - γ t) = f₀ (x - γ t) :=
    Measure.ae_ae_of_ae_prod (hmp.quasiMeasurePreserving.ae
      (Measure.quasiMeasurePreserving_fst.ae hff₀))
  filter_upwards [hae_fin, hae_eq] with x hx_fin hx_eq
  have hx_sm₀ : StronglyMeasurable (fun t : ℝ ↦ f₀ (x - γ t)) :=
    hf₀_sm.comp_measurable (measurable_const.sub hγ)
  have hf_mem2 : MemLp (fun t : ℝ ↦ f₀ (x - γ t)) 2 ν := by
    change eLpNorm (fun t : ℝ ↦ f₀ (x - γ t)) 2 ν < ∞
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      hx_sm₀.aestronglyMeasurable, ENNReal.toReal_ofNat]
    exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) hx_fin.ne
  have hf_int : Integrable (fun t : ℝ ↦ f₀ (x - γ t)) ν :=
    (hf_mem2.mono_exponent one_le_two).integrable le_rfl
  have hbound : ∀ (w : ℝ → ℂ), Measurable w →
      (∀ t ∈ dyadicShellSet k, ‖w t‖ ≤ ((2 : ℝ) ^ k)⁻¹) →
      Integrable (fun t : ℝ ↦ f (x - γ t) * w t) ν := fun w hw hwb ↦ by
    have h0 : Integrable (fun t : ℝ ↦ f₀ (x - γ t) * w t) ν :=
      (hf_int.norm.const_mul ((2 : ℝ) ^ k)⁻¹).mono'
        (hx_sm₀.aestronglyMeasurable.mul hw.aestronglyMeasurable)
        ((ae_restrict_mem (measurableSet_dyadicShellSet k)).mono fun t ht ↦ by
          rw [norm_mul, mul_comm]
          exact mul_le_mul_of_nonneg_right (hwb t ht) (norm_nonneg _))
    exact h0.congr (hx_eq.mono fun t ht ↦ by simp only [ht])
  refine ⟨?_, ?_⟩
  · have h1 := hbound (fun t : ℝ ↦ (t : ℂ)⁻¹)
      (Complex.continuous_ofReal.measurable.inv) fun t ht ↦ by
        rw [norm_inv, Complex.norm_real, Real.norm_eq_abs]
        exact inv_anti₀ (zpow_pos two_pos k) ht.1
    exact h1.congr (Eventually.of_forall fun t ↦ (div_eq_mul_inv _ _).symm)
  · have h2 := hbound (fun t : ℝ ↦ ((|t| : ℝ) : ℂ)⁻¹)
      ((Complex.continuous_ofReal.comp continuous_abs).measurable.inv) fun t ht ↦ by
        rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (abs_nonneg _)]
        exact inv_anti₀ (zpow_pos two_pos k) ht.1
    exact h2.congr (Eventually.of_forall fun t ↦ (div_eq_mul_inv _ _).symm)

private lemma curvedDyadic_ae_congr {d : ℕ} {γ : ℝ → E d} (hγ : Measurable γ) (k : ℤ)
    {f g : E d → ℂ} (hfg : f =ᵐ[volume] g) :
    curvedDyadicOp γ k f =ᵐ[volume] curvedDyadicOp γ k g ∧
    curvedDyadicAbsOp γ k f =ᵐ[volume] curvedDyadicAbsOp γ k g := by
  set ν : Measure ℝ := volume.restrict (dyadicShellSet k)
  have hae : ∀ᵐ x ∂volume, ∀ᵐ t ∂ν, f (x - γ t) = g (x - γ t) :=
    Measure.ae_ae_of_ae_prod ((measurePreserving_sub_curve_prod hγ ν).quasiMeasurePreserving.ae
      (Measure.quasiMeasurePreserving_fst.ae hfg))
  exact ⟨hae.mono fun _ hx ↦ by
      simp_rw [curvedDyadicOp_apply]; exact integral_congr_ae (hx.mono fun _ ht ↦ by simp [ht]),
    hae.mono fun _ hx ↦ by
      simp_rw [curvedDyadicAbsOp_apply]; exact integral_congr_ae (hx.mono fun _ ht ↦ by simp [ht])⟩

private lemma curvedDyadicMaximal_ae_congr {d : ℕ} {γ : ℝ → E d} (hγ : Measurable γ)
    {f g : E d → ℂ} (hfg : f =ᵐ[volume] g) :
    curvedDyadicMaximal γ f =ᵐ[volume] curvedDyadicMaximal γ g := by
  have hall : ∀ᵐ x ∂volume, ∀ k : ℤ,
      ∀ᵐ t ∂(volume.restrict (dyadicShellSet k)), f (x - γ t) = g (x - γ t) :=
    ae_all_iff.mpr fun k ↦
      Measure.ae_ae_of_ae_prod
        ((measurePreserving_sub_curve_prod hγ
            (volume.restrict (dyadicShellSet k))).quasiMeasurePreserving.ae
          (Measure.quasiMeasurePreserving_fst.ae hfg))
  filter_upwards [hall] with x hx
  simp_rw [curvedDyadicMaximal_apply]
  exact iSup_congr fun k ↦ lintegral_congr_ae ((hx k).mono fun _ ht ↦ by simp only [ht])

private lemma integrable_anisotropicGaussian_mul_of_memLp_two {d : ℕ} (α : Fin d → ℝ) (k : ℤ)
    {f : E d → ℂ} (hf : MemLp f 2 volume) (x : E d) :
    Integrable (fun y : E d ↦ (anisotropicGaussian α k (x - y) : ℂ) * f y) volume := by
  have hint1 : Integrable (fun y : E d ↦ anisotropicGaussian α k (x - y)) volume := by
    simpa using (integrable_anisotropicGaussian α k).comp_sub_left x
  have hbd : ∀ y, anisotropicGaussian α k (x - y) ≤ ∏ i : Fin d, ((2 : ℝ) ^ k) ^ (-α i) := by
    intro y; rw [anisotropicGaussian_def]
    gcongr with a _
    · exact fun _ _ ↦ gaussian1D_nonneg _ _
    · have ht : 0 < ((2 : ℝ) ^ k) ^ α a := Real.rpow_pos_of_pos (zpow_pos two_pos k) _
      rw [gaussian1D_of_pos ht, Real.rpow_neg (zpow_nonneg zero_le_two k)]
      exact mul_le_of_le_one_right (inv_nonneg.mpr ht.le)
        (Real.exp_le_one_iff.mpr
          (by nlinarith [Real.pi_pos, sq_nonneg ((x - y) a / ((2 : ℝ) ^ k) ^ α a)]))
  have hsm : AEStronglyMeasurable (fun y : E d ↦ (anisotropicGaussian α k (x - y) : ℂ)) volume :=
    Complex.continuous_ofReal.comp_aestronglyMeasurable hint1.aestronglyMeasurable
  exact ((memLp_two_iff_integrable_sq_norm hsm).mpr
    ((hint1.const_mul (∏ i : Fin d, ((2 : ℝ) ^ k) ^ (-α i))).mono' (hsm.norm.pow 2)
      (Eventually.of_forall fun y ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _), Complex.norm_real,
          Real.norm_of_nonneg (anisotropicGaussian_nonneg α k _), sq]
        exact mul_le_mul_of_nonneg_right (hbd y)
          (anisotropicGaussian_nonneg α k (x - y))))).integrable_mul hf

private lemma anisotropicGaussianConv_congr_ae {d : ℕ} (α : Fin d → ℝ) (k : ℤ)
    {f g : E d → ℂ} (hfg : f =ᵐ[volume] g) (x : E d) :
    anisotropicGaussianConv α k f x = anisotropicGaussianConv α k g x := by
  rw [anisotropicGaussianConv_apply, anisotropicGaussianConv_apply]
  exact integral_congr_ae (hfg.mono fun _ hy ↦ by simp only [hy])

private lemma anisotropicLP_congr_ae {d : ℕ} (α : Fin d → ℝ) (j : ℤ)
    {f g : E d → ℂ} (hfg : f =ᵐ[volume] g) (x : E d) :
    anisotropicLP α j f x = anisotropicLP α j g x := by
  simp only [anisotropicLP_apply, anisotropicGaussianConv_congr_ae α _ hfg x]

private lemma curvedDyadicCancelOp_ae_congr {d : ℕ} (α : Fin d → ℝ) {γ : ℝ → E d}
    (hγ : Measurable γ) (k : ℤ) {f g : E d → ℂ} (hfg : f =ᵐ[volume] g) :
    curvedDyadicCancelOp α γ k f =ᵐ[volume] curvedDyadicCancelOp α γ k g := by
  filter_upwards [(curvedDyadic_ae_congr hγ k hfg).2] with x hx
  simp only [curvedDyadicCancelOp_apply, hx, anisotropicGaussianConv_congr_ae α k hfg x]

private lemma exists_mkL2CLM {d : ℕ} (T : (E d → ℂ) → (E d → ℂ)) {C : ℝ≥0∞} (hC_ne : C ≠ ∞)
    (hT_bound : ∀ {f}, AEStronglyMeasurable f volume →
      eLpNorm (T f) 2 volume ≤ C * eLpNorm f 2 volume)
    (hT_add : ∀ {f g}, MemLp f 2 volume → MemLp g 2 volume →
      T (fun x ↦ f x + g x) =ᵐ[volume] fun x ↦ T f x + T g x)
    (hT_smul : ∀ (c : ℂ) {f}, MemLp f 2 volume →
      T (fun x ↦ c * f x) =ᵐ[volume] fun x ↦ c * T f x)
    (hT_congr : ∀ {f g}, MemLp f 2 volume → f =ᵐ[volume] g → T f =ᵐ[volume] T g) :
    ∃ L : Lp ℂ 2 (volume : Measure (E d)) →L[ℂ] Lp ℂ 2 (volume : Measure (E d)),
      ∀ (f : E d → ℂ) (hf : MemLp f 2 volume), (L (hf.toLp f) : E d → ℂ) =ᵐ[volume] T f := by
  have hmem : ∀ f : Lp ℂ 2 (volume : Measure (E d)), MemLp (T f) 2 volume := fun f ↦
    (hT_bound (Lp.aestronglyMeasurable f)).trans_lt
      (ENNReal.mul_lt_top hC_ne.lt_top (Lp.memLp f).eLpNorm_lt_top)
  let toLin : Lp ℂ 2 (volume : Measure (E d)) →ₗ[ℂ] Lp ℂ 2 (volume : Measure (E d)) :=
    { toFun := fun f ↦ (hmem f).toLp (T f)
      map_add' := fun f g ↦ Lp.ext <| by
        filter_upwards [(hmem (f + g)).coeFn_toLp,
          hT_congr (Lp.memLp (f + g)) (Lp.coeFn_add f g), hT_add (Lp.memLp f) (Lp.memLp g),
          Lp.coeFn_add ((hmem f).toLp (T f)) ((hmem g).toLp (T g)),
          (hmem f).coeFn_toLp, (hmem g).coeFn_toLp] with _ h1 h2 h3 h4 h5 h6
        exact h1.trans (h2.trans (h3.trans (by rw [h4, Pi.add_apply, h5, h6])))
      map_smul' := fun c f ↦ Lp.ext <| by
        filter_upwards [(hmem (c • f)).coeFn_toLp,
          hT_congr (Lp.memLp (c • f)) (Lp.coeFn_smul c f), hT_smul c (Lp.memLp f),
          Lp.coeFn_smul c ((hmem f).toLp (T f)), (hmem f).coeFn_toLp] with _ h1 h2 h3 h4 h5
        exact h1.trans (h2.trans (h3.trans
          (by rw [RingHom.id_apply, h4, Pi.smul_apply, smul_eq_mul, h5]))) }
  exact ⟨toLin.mkContinuous C.toReal fun f ↦ by
      change ‖(hmem f).toLp (T f)‖ ≤ C.toReal * ‖f‖
      rw [Lp.norm_toLp, Lp.norm_def, ← ENNReal.toReal_mul]
      exact ENNReal.toReal_mono (ENNReal.mul_ne_top hC_ne (Lp.memLp f).eLpNorm_lt_top.ne)
        (hT_bound (Lp.aestronglyMeasurable f)),
    fun f hf ↦ ((hmem (hf.toLp f)).coeFn_toLp).trans
      (hT_congr (Lp.memLp (hf.toLp f)) hf.coeFn_toLp)⟩

private lemma exists_clm_anisotropicLP {d : ℕ} (α : Fin d → ℝ) (j : ℤ) :
    ∃ L : Lp ℂ 2 (volume : Measure (E d)) →L[ℂ] Lp ℂ 2 (volume : Measure (E d)),
      ∀ (f : E d → ℂ) (hf : MemLp f 2 volume),
        (L (hf.toLp f) : E d → ℂ) =ᵐ[volume] anisotropicLP α j f :=
  exists_mkL2CLM (anisotropicLP α j) ENNReal.ofNat_ne_top
    (fun hf ↦ eLpNorm_anisotropicLP_le α j one_le_two hf)
    (fun hf hg ↦ Eventually.of_forall fun x ↦ by
      simp only [anisotropicLP_apply, anisotropicGaussianConv_apply, mul_add]
      rw [integral_add (integrable_anisotropicGaussian_mul_of_memLp_two α j hf x)
          (integrable_anisotropicGaussian_mul_of_memLp_two α j hg x),
        integral_add (integrable_anisotropicGaussian_mul_of_memLp_two α (j + 1) hf x)
          (integrable_anisotropicGaussian_mul_of_memLp_two α (j + 1) hg x)]
      ring)
    (fun c {f} _ ↦ Eventually.of_forall fun x ↦ by
      simp only [anisotropicLP_apply, anisotropicGaussianConv_apply]
      have hsc : ∀ m, (∫ y, (anisotropicGaussian α m (x - y) : ℂ) * (c * f y)) =
          c * ∫ y, (anisotropicGaussian α m (x - y) : ℂ) * f y := fun m ↦ by
        rw [← integral_const_mul]; exact integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)
      rw [hsc j, hsc (j + 1)]; ring)
    (fun _ hfg ↦ Eventually.of_forall fun x ↦ anisotropicLP_congr_ae α j hfg x)

private lemma exists_clm_curvedDyadicOp {d : ℕ} {γ : ℝ → E d} (hγ : Measurable γ) (k : ℤ) :
    ∃ L : Lp ℂ 2 (volume : Measure (E d)) →L[ℂ] Lp ℂ 2 (volume : Measure (E d)),
      ∀ (f : E d → ℂ) (hf : MemLp f 2 volume),
        (L (hf.toLp f) : E d → ℂ) =ᵐ[volume] curvedDyadicOp γ k f :=
  exists_mkL2CLM (curvedDyadicOp γ k) ENNReal.ofReal_ne_top
    (fun hf ↦ eLpNorm_curvedDyadicOp_le hγ k one_le_two hf)
    (fun hf hg ↦ by
      filter_upwards [ae_integrableOn_dyadicShell_of_memLp_two hγ k hf,
        ae_integrableOn_dyadicShell_of_memLp_two hγ k hg] with x hfx hgx
      simp only [curvedDyadicOp_apply, add_div]
      exact integral_add hfx.1 hgx.1)
    (fun c {f} hf ↦ by
      filter_upwards [ae_integrableOn_dyadicShell_of_memLp_two hγ k hf] with x _
      simp only [curvedDyadicOp_apply, mul_div_assoc, integral_const_mul])
    (fun _ hfg ↦ (curvedDyadic_ae_congr hγ k hfg).1)

private lemma exists_clm_curvedDyadicCancelOp {d : ℕ} (α : Fin d → ℝ) {γ : ℝ → E d}
    (hγ : Measurable γ) (k : ℤ) :
    ∃ L : Lp ℂ 2 (volume : Measure (E d)) →L[ℂ] Lp ℂ 2 (volume : Measure (E d)),
      ∀ (f : E d → ℂ) (hf : MemLp f 2 volume),
        (L (hf.toLp f) : E d → ℂ) =ᵐ[volume] curvedDyadicCancelOp α γ k f :=
  exists_mkL2CLM (curvedDyadicCancelOp α γ k) ENNReal.ofReal_ne_top
    (fun hf ↦ eLpNorm_curvedDyadicCancelOp_le α hγ k one_le_two hf)
    (fun hf hg ↦ by
      filter_upwards [ae_integrableOn_dyadicShell_of_memLp_two hγ k hf,
        ae_integrableOn_dyadicShell_of_memLp_two hγ k hg] with x hfx hgx
      simp only [curvedDyadicCancelOp_apply, curvedDyadicAbsOp_apply,
        anisotropicGaussianConv_apply, add_div, mul_add]
      rw [integral_add hfx.2 hgx.2,
        integral_add (integrable_anisotropicGaussian_mul_of_memLp_two α k hf x)
          (integrable_anisotropicGaussian_mul_of_memLp_two α k hg x)]
      ring)
    (fun c {f} hf ↦ by
      filter_upwards [ae_integrableOn_dyadicShell_of_memLp_two hγ k hf] with x _
      simp only [curvedDyadicCancelOp_apply, curvedDyadicAbsOp_apply,
        anisotropicGaussianConv_apply, mul_div_assoc, integral_const_mul]
      rw [show (∫ y, (anisotropicGaussian α k (x - y) : ℂ) * (c * f y)) =
          c * ∫ y, (anisotropicGaussian α k (x - y) : ℂ) * f y by
        rw [← integral_const_mul]; exact integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)]
      ring)
    (fun _ hfg ↦ curvedDyadicCancelOp_ae_congr α hγ k hfg)

private lemma Lp_coeFn_finset_sum {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    {p : ℝ≥0∞} (s : Finset ι) (f : ι → Lp ℂ p μ) :
    ((∑ i ∈ s, f i : Lp ℂ p μ) : α → ℂ) =ᵐ[μ] fun x ↦ ∑ i ∈ s, (f i : α → ℂ) x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (Lp.coeFn_zero ℂ p μ).mono fun _ hx ↦ hx
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (f a) (∑ i ∈ s, f i), ih] with _ h1 h2
    rw [h1, Pi.add_apply, h2, Finset.sum_insert ha]

end Helpers

/-! ### 2. Maximal Operator Bootstrap for $1 < p \le 2$ -/
section MaximalBootstrap

private lemma eLpNorm_sq_cancelOp_comp_LP_Lr {d : ℕ} {α : Fin d → ℝ}
    (hα_pos : ∀ i, 0 < α i) {γ : ℝ → E d} (hγ : Measurable γ)
    {q₀ : ℝ} (hq₀ : 1 < q₀) {B : ℝ≥0}
    (hmax : ∀ g : E d → ℂ, AEStronglyMeasurable g volume →
      eLpNorm (curvedDyadicMaximal γ g) (ENNReal.ofReal q₀) volume ≤
        (B : ℝ≥0∞) * eLpNorm g (ENNReal.ofReal q₀) volume) :
    let r : ℝ := 2 * q₀ / (q₀ + 1)
    ∃ M₁ : ℝ≥0, ∀ (j : ℤ) (F : Finset ℤ) (f : E d → ℂ), AEStronglyMeasurable f volume →
      eLpNorm (fun x ↦
          (∑ k ∈ F, ‖curvedDyadicCancelOp α γ k (anisotropicLP α (j + k) f) x‖ ^ 2) ^ (1 / 2 : ℝ))
        (ENNReal.ofReal r) volume ≤ (M₁ : ℝ≥0∞) * eLpNorm f (ENNReal.ofReal r) volume := by
  intro r
  have hr1 : 1 < r := by dsimp [r]; rw [one_lt_div (by linarith)]; linarith
  have hr1_enn : (1 : ℝ≥0∞) ≤ ENNReal.ofReal r := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hr1.le
  obtain ⟨Cg, hCg⟩ := exists_eLpNorm_sq_anisotropicGaussianConv_le (d := d) hα_pos hr1
  obtain ⟨Clp, hClp⟩ := exists_eLpNorm_anisotropicLPSquare_le (d := d) hα_pos hr1
  let Cabs : ℝ≥0 := Real.toNNReal (Real.sqrt (2 * Real.log 2 * B))
  let M₁ : ℝ≥0 := (Cabs + Real.toNNReal (2 * Real.log 2) * Cg) * Clp
  refine ⟨M₁, fun j F f hf ↦ ?_⟩
  have hP_meas : ∀ k ∈ F, AEStronglyMeasurable (anisotropicLP α (j + k) f) volume :=
    fun k _ ↦ aestronglyMeasurable_anisotropicLP α (j + k) hf
  have hA_meas : ∀ k ∈ F, AEStronglyMeasurable
      (curvedDyadicAbsOp γ k (anisotropicLP α (j + k) f)) volume :=
    fun k hk ↦ aestronglyMeasurable_curvedDyadicAbsOp hγ k (hP_meas k hk)
  have hG_meas : ∀ k ∈ F, AEStronglyMeasurable
      (anisotropicGaussianConv α k (anisotropicLP α (j + k) f)) volume :=
    fun k hk ↦ aestronglyMeasurable_anisotropicGaussianConv α k (hP_meas k hk)
  have hD_meas : ∀ k ∈ F, AEStronglyMeasurable
      (curvedDyadicCancelOp α γ k (anisotropicLP α (j + k) f)) volume :=
    fun k hk ↦ aestronglyMeasurable_curvedDyadicCancelOp α hγ k (hP_meas k hk)
  rw [eLpNorm_sq_sum_eq_toLp _ _ hD_meas]
  have hvec_eq : (fun x ↦ WithLp.toLp 2 (fun k : F ↦
      curvedDyadicCancelOp α γ k.1 (anisotropicLP α (j + k.1) f) x)) =
      (fun x ↦ WithLp.toLp 2
        (fun k : F ↦ curvedDyadicAbsOp γ k.1 (anisotropicLP α (j + k.1) f) x)) -
      ((2 * Real.log 2 : ℝ) : ℂ) •
        (fun x ↦ WithLp.toLp 2
          (fun k : F ↦ anisotropicGaussianConv α k.1 (anisotropicLP α (j + k.1) f) x)) := by
    ext x k; simp [curvedDyadicCancelOp_apply]
  have hlog : 0 ≤ 2 * Real.log 2 := by positivity
  have hLP_shift : eLpNorm (fun x ↦ (∑ k ∈ F, ‖anisotropicLP α (j + k) f x‖ ^ 2) ^ (1 / 2 : ℝ))
      (ENNReal.ofReal r) volume ≤ (Clp : ℝ≥0∞) * eLpNorm f (ENNReal.ofReal r) volume := by
    have hsum_eq : ∀ x : E d, ∑ k ∈ F, ‖anisotropicLP α (j + k) f x‖ ^ 2 =
        ∑ m ∈ F.image (j + ·), ‖anisotropicLP α m f x‖ ^ 2 := fun x ↦
      (Finset.sum_image (f := fun m ↦ ‖anisotropicLP α m f x‖ ^ 2)
        fun _ _ _ _ h ↦ add_left_cancel h).symm
    simp_rw [hsum_eq]; exact hClp (F.image (j + ·)) f hf
  have hAbs_bd := eLpNorm_sq_dyadicCurve_le_of_maximal_lt_two hγ hq₀ hmax F
    (fun k ↦ anisotropicLP α (j + k) f) hP_meas
  have hGauss_bd := hCg F (fun k ↦ anisotropicLP α (j + k) f) hP_meas
  calc eLpNorm (fun x ↦ WithLp.toLp 2 (fun k : F ↦
          curvedDyadicCancelOp α γ k.1 (anisotropicLP α (j + k.1) f) x))
        (ENNReal.ofReal r) volume
      ≤ eLpNorm (fun x ↦ WithLp.toLp 2 (fun k : F ↦
            curvedDyadicAbsOp γ k.1 (anisotropicLP α (j + k.1) f) x))
          (ENNReal.ofReal r) volume +
        eLpNorm (((2 * Real.log 2 : ℝ) : ℂ) • fun x ↦ WithLp.toLp 2 (fun k : F ↦
            anisotropicGaussianConv α k.1 (anisotropicLP α (j + k.1) f) x))
          (ENNReal.ofReal r) volume := by rw [hvec_eq]; exact eLpNorm_sub_le hr1_enn
    _ = eLpNorm (fun x ↦ (∑ k ∈ F, ‖curvedDyadicAbsOp γ k (anisotropicLP α (j + k) f) x‖ ^ 2) ^
            (1 / 2 : ℝ)) (ENNReal.ofReal r) volume +
        ENNReal.ofReal (2 * Real.log 2) *
          eLpNorm (fun x ↦ (∑ k ∈ F,
              ‖anisotropicGaussianConv α k (anisotropicLP α (j + k) f) x‖ ^ 2) ^ (1 / 2 : ℝ))
            (ENNReal.ofReal r) volume := by
        rw [eLpNorm_const_smul, eNorm_ofReal_complex hlog,
          ← eLpNorm_sq_sum_eq_toLp _ _ hA_meas, ← eLpNorm_sq_sum_eq_toLp _ _ hG_meas]
    _ ≤ (Cabs : ℝ≥0∞) * eLpNorm (fun x ↦ (∑ k ∈ F, ‖anisotropicLP α (j + k) f x‖ ^ 2) ^ (1 / 2 : ℝ))
            (ENNReal.ofReal r) volume +
        ENNReal.ofReal (2 * Real.log 2) *
          ((Cg : ℝ≥0∞) * eLpNorm (fun x ↦
              (∑ k ∈ F, ‖anisotropicLP α (j + k) f x‖ ^ 2) ^ (1 / 2 : ℝ))
            (ENNReal.ofReal r) volume) :=
        add_le_add hAbs_bd (mul_le_mul_of_nonneg_left hGauss_bd zero_le)
    _ = ((Cabs + Real.toNNReal (2 * Real.log 2) * Cg : ℝ≥0) : ℝ≥0∞) *
          eLpNorm (fun x ↦ (∑ k ∈ F, ‖anisotropicLP α (j + k) f x‖ ^ 2) ^ (1 / 2 : ℝ))
            (ENNReal.ofReal r) volume := by
        rw [← mul_assoc, ← add_mul, ENNReal.coe_add, ENNReal.coe_mul,
          show ENNReal.ofReal (2 * Real.log 2) = (Real.toNNReal (2 * Real.log 2) : ℝ≥0∞) by
            rw [← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ hlog]]
    _ ≤ ((Cabs + Real.toNNReal (2 * Real.log 2) * Cg : ℝ≥0) : ℝ≥0∞) *
          ((Clp : ℝ≥0∞) * eLpNorm f (ENNReal.ofReal r) volume) :=
        mul_le_mul_of_nonneg_left hLP_shift zero_le
    _ = (M₁ : ℝ≥0∞) * eLpNorm f (ENNReal.ofReal r) volume := by
        rw [← mul_assoc, ENNReal.coe_mul]

private lemma exists_eLpNorm_sq_cancelOp_le_of_maximal {d : ℕ} (hd : 0 < d) {α : Fin d → ℝ}
    (hα_gt : ∀ i, 1 < α i) {γ : ℝ → E d} (hγ : IsHomogeneousCurve α γ)
    {q₀ : ℝ} (hq₀ : 1 < q₀) {B : ℝ≥0}
    (hmax : ∀ g : E d → ℂ, AEStronglyMeasurable g volume →
      eLpNorm (curvedDyadicMaximal γ g) (ENNReal.ofReal q₀) volume ≤
        (B : ℝ≥0∞) * eLpNorm g (ENNReal.ofReal q₀) volume)
    {p : ℝ} (hp_gt : 2 * q₀ / (q₀ + 1) < p) (hp_lt : p < 2) :
    ∃ C : ℝ≥0, ∀ (F : Finset ℤ) (f : E d → ℂ),
      MemLp f 2 volume → MemLp f (ENNReal.ofReal p) volume →
      eLpNorm (fun x ↦ (∑ k ∈ F, ‖curvedDyadicCancelOp α γ k f x‖ ^ 2) ^ (1 / 2 : ℝ))
        (ENNReal.ofReal p) volume ≤ (C : ℝ≥0∞) * eLpNorm f (ENNReal.ofReal p) volume := by
  have hα_pos : ∀ i, 0 < α i := ((isHomogeneousCurve_iff α γ).mp hγ).1
  set r : ℝ := 2 * q₀ / (q₀ + 1)
  have hr1 : 1 < r := by dsimp [r]; rw [one_lt_div (by linarith)]; linarith
  have hr2 : r ≤ 2 := by dsimp [r]; rw [div_le_iff₀ (by linarith)]; linarith
  have hp1 : 1 < p := hr1.trans hp_gt
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hr0 : 0 < r := zero_lt_one.trans hr1
  have hr_inv_gt : (2 : ℝ)⁻¹ < r⁻¹ := by
    rw [inv_lt_inv₀ two_pos hr0]; exact hp_gt.trans hp_lt
  let θ : ℝ := (p⁻¹ - (2 : ℝ)⁻¹) / (r⁻¹ - (2 : ℝ)⁻¹)
  have hθ_pos : 0 < θ := div_pos (sub_pos.mpr (inv_strictAnti₀ hp0 hp_lt)) (sub_pos.mpr hr_inv_gt)
  have hθ_lt : θ < 1 := by
    dsimp [θ]; rw [div_lt_one (sub_pos.mpr hr_inv_gt)]
    exact sub_lt_sub_right (inv_strictAnti₀ hr0 hp_gt) _
  have hp_interp : p⁻¹ = (1 - θ) * (2 : ℝ)⁻¹ + θ * r⁻¹ := by
    have hne : r⁻¹ - (2 : ℝ)⁻¹ ≠ 0 := (sub_pos.mpr hr_inv_gt).ne'
    have hmul : θ * (r⁻¹ - (2 : ℝ)⁻¹) = p⁻¹ - (2 : ℝ)⁻¹ := div_mul_cancel₀ _ hne
    linarith
  obtain ⟨C₀, ε, hε_pos, hL2⟩ := exists_eLpNorm_sq_cancelOp_comp_LP_two_le hd hα_gt hγ
  obtain ⟨M₁, hLr⟩ := eLpNorm_sq_cancelOp_comp_LP_Lr hα_pos hγ.measurable hq₀ hmax
  choose P_clm hP_clm using fun j : ℤ ↦ exists_clm_anisotropicLP α j
  choose D_clm hD_clm using fun k : ℤ ↦ exists_clm_curvedDyadicCancelOp α hγ.measurable k
  let δ : ℝ := (1 - θ) * ε
  have hδ_pos : 0 < δ := mul_pos (sub_pos.mpr hθ_lt) hε_pos
  have h1q : 0 < 1 - (2 : ℝ) ^ (-δ) := by
    rw [sub_pos, Real.rpow_neg zero_le_two]
    exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow one_lt_two hδ_pos)
  let Cstep : ℝ≥0 := TauCeti.kahaneConst p 2 * C₀ ^ (1 - θ) * M₁ ^ θ
  let Ctot : ℝ≥0 := Cstep * Real.toNNReal (2 / (1 - (2 : ℝ) ^ (-δ)))
  refine ⟨Ctot, fun F f hf2 hfp ↦ ?_⟩
  have hpiece : ∀ j : ℤ,
      eLpNorm (fun x ↦ WithLp.toLp 2 (fun k : F ↦
          curvedDyadicCancelOp α γ k.1 (anisotropicLP α (j + k.1) f) x))
        (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal ((Cstep : ℝ) * (2 : ℝ) ^ (-δ * |(j : ℝ)|)) *
          eLpNorm f (ENNReal.ofReal p) volume := fun j ↦ by
    let U : F → Lp ℂ 2 (volume : Measure (E d)) →L[ℂ] Lp ℂ 2 (volume : Measure (E d)) :=
      fun k ↦ (D_clm k.1).comp (P_clm (j + k.1))
    have hU_ae : ∀ (g : Lp ℂ 2 (volume : Measure (E d))) (k : F),
        (U k g : E d → ℂ) =ᵐ[volume]
          curvedDyadicCancelOp α γ k.1 (anisotropicLP α (j + k.1) g) := fun g k ↦ by
      have hg2 : MemLp (g : E d → ℂ) 2 volume := Lp.memLp g
      have hPg : (P_clm (j + k.1) g : E d → ℂ) =ᵐ[volume] anisotropicLP α (j + k.1) g := by
        have h1 := hP_clm (j + k.1) g hg2
        rwa [Lp.toLp_coeFn g hg2] at h1
      have hPg2 : MemLp (P_clm (j + k.1) g : E d → ℂ) 2 volume := Lp.memLp _
      have h1 := hD_clm k.1 (P_clm (j + k.1) g) hPg2
      rw [Lp.toLp_coeFn _ hPg2] at h1
      exact h1.trans (curvedDyadicCancelOp_ae_congr α hγ.measurable k.1 hPg)
    have hsq_ae : ∀ g : Lp ℂ 2 (volume : Measure (E d)),
        (fun x ↦ (∑ k : F, ‖U k g x‖ ^ 2) ^ (1 / 2 : ℝ)) =ᵐ[volume]
          fun x ↦ (∑ k ∈ F,
            ‖curvedDyadicCancelOp α γ k (anisotropicLP α (j + k) g) x‖ ^ 2) ^ (1 / 2 : ℝ) := by
      intro g
      filter_upwards [ae_all_iff.mpr (hU_ae g)] with x hx
      congr 1; rw [← Finset.sum_attach F]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [hx k]
    let d_j : ℝ≥0 := Real.toNNReal ((2 : ℝ) ^ (-ε * |(j : ℝ)|))
    let M₀ : ℝ≥0 := C₀ * d_j
    have hM₀_eq : (M₀ : ℝ≥0∞) = ENNReal.ofReal ((C₀ : ℝ) * (2 : ℝ) ^ (-ε * |(j : ℝ)|)) := by
      rw [← ENNReal.ofReal_coe_nnreal, NNReal.coe_mul,
        Real.coe_toNNReal _ (Real.rpow_nonneg zero_le_two _)]
    have h0 : ∀ g : Lp ℂ 2 (volume : Measure (E d)),
        eLpNorm (fun x ↦ (∑ k : F, ‖U k g x‖ ^ 2) ^ (1 / 2 : ℝ)) 2 volume ≤
          (M₀ : ℝ≥0∞) * eLpNorm g 2 volume := fun g ↦ by
      rw [eLpNorm_congr_ae (hsq_ae g), hM₀_eq]
      exact hL2 j F g (Lp.aestronglyMeasurable g)
    have h1 : ∀ g : Lp ℂ 2 (volume : Measure (E d)), MemLp g (ENNReal.ofReal r) volume →
        eLpNorm (fun x ↦ (∑ k : F, ‖U k g x‖ ^ 2) ^ (1 / 2 : ℝ)) (ENNReal.ofReal r) volume ≤
          (M₁ : ℝ≥0∞) * eLpNorm g (ENNReal.ofReal r) volume := fun g _ ↦ by
      rw [eLpNorm_congr_ae (hsq_ae g)]
      exact hLr j F g (Lp.aestronglyMeasurable g)
    have hint := eLpNorm_sq_apply_le_of_L2_and_Lr U hr1 hr2 ⟨hθ_pos, hθ_lt⟩ hp_interp h0 h1
      (hf2.toLp f) (hfp.ae_eq hf2.coeFn_toLp.symm)
    have hf_ae : (fun x ↦ (∑ k : F, ‖U k (hf2.toLp f) x‖ ^ 2) ^ (1 / 2 : ℝ)) =ᵐ[volume]
        fun x ↦ (∑ k ∈ F,
          ‖curvedDyadicCancelOp α γ k (anisotropicLP α (j + k) f) x‖ ^ 2) ^ (1 / 2 : ℝ) := by
      filter_upwards [hsq_ae (hf2.toLp f), ae_all_iff.mpr fun k : F ↦
        curvedDyadicCancelOp_ae_congr α hγ.measurable k.1
          (Eventually.of_forall fun x ↦ anisotropicLP_congr_ae α (j + k.1) hf2.coeFn_toLp x)]
        with x hx1 hx2
      rw [hx1]; congr 1; rw [← Finset.sum_attach F, ← Finset.sum_attach F]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [hx2 k]
    rw [eLpNorm_congr_ae hf_ae, eLpNorm_congr_ae hf2.coeFn_toLp] at hint
    rw [← eLpNorm_sq_sum_eq_toLp _ _ (fun k _ ↦
      aestronglyMeasurable_curvedDyadicCancelOp α hγ.measurable k
        (aestronglyMeasurable_anisotropicLP α (j + k) hf2.aestronglyMeasurable))]
    refine hint.trans_eq ?_
    congr 1; rw [← ENNReal.ofReal_coe_nnreal]; congr 1
    push_cast [M₀, Cstep, d_j, δ]
    rw [Real.coe_toNNReal _ (Real.rpow_nonneg zero_le_two _),
      Real.mul_rpow (NNReal.coe_nonneg C₀) (Real.rpow_nonneg zero_le_two _),
      ← Real.rpow_mul zero_le_two]
    ring_nf
  let u : ℕ → E d → EuclideanSpace ℂ F := fun N x ↦
    WithLp.toLp 2 (fun k : F ↦ ∑ j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
      curvedDyadicCancelOp α γ k.1 (anisotropicLP α (j + k.1) f) x)
  let v : E d → EuclideanSpace ℂ F := fun x ↦
    WithLp.toLp 2 (fun k : F ↦ curvedDyadicCancelOp α γ k.1 f x)
  have hv_meas : AEStronglyMeasurable v volume := aestronglyMeasurable_toLp_finset _ fun k _ ↦
    aestronglyMeasurable_curvedDyadicCancelOp α hγ.measurable k hf2.aestronglyMeasurable
  have hu_meas : ∀ N, AEStronglyMeasurable (u N) volume := fun N ↦
    aestronglyMeasurable_toLp_finset _ fun k _ ↦
      Finset.aestronglyMeasurable_fun_sum _ fun j _ ↦
        aestronglyMeasurable_curvedDyadicCancelOp α hγ.measurable k
          (aestronglyMeasurable_anisotropicLP α (j + k) hf2.aestronglyMeasurable)
  have hu_bd : ∀ N, eLpNorm (u N) (ENNReal.ofReal p) volume ≤
      (Ctot : ℝ≥0∞) * eLpNorm f (ENNReal.ofReal p) volume := fun N ↦ by
    have hu_eq : u N = ∑ j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        fun x ↦ WithLp.toLp 2 (fun k : F ↦
          curvedDyadicCancelOp α γ k.1 (anisotropicLP α (j + k.1) f) x) := by
      ext x k; simp [u]
    have hp1_enn : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
      rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp1.le
    calc eLpNorm (u N) (ENNReal.ofReal p) volume
        ≤ ∑ j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
            eLpNorm (fun x ↦ WithLp.toLp 2 (fun k : F ↦
              curvedDyadicCancelOp α γ k.1 (anisotropicLP α (j + k.1) f) x))
              (ENNReal.ofReal p) volume := by rw [hu_eq]; exact eLpNorm_sum_le hp1_enn
      _ ≤ ∑ j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
            ENNReal.ofReal ((Cstep : ℝ) * (2 : ℝ) ^ (-δ * |(j : ℝ)|)) *
              eLpNorm f (ENNReal.ofReal p) volume := Finset.sum_le_sum fun j _ ↦ hpiece j
      _ = (∑ j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
            ENNReal.ofReal ((Cstep : ℝ) * (2 : ℝ) ^ (-δ * |(j : ℝ)|))) *
            eLpNorm f (ENNReal.ofReal p) volume := (Finset.sum_mul _ _ _).symm
      _ ≤ (Ctot : ℝ≥0∞) * eLpNorm f (ENNReal.ofReal p) volume := by
          refine mul_le_mul_of_nonneg_right ?_ zero_le
          rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ by positivity), ← Finset.mul_sum,
            ← ENNReal.ofReal_coe_nnreal]
          refine ENNReal.ofReal_le_ofReal ?_
          calc (Cstep : ℝ) * ∑ j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (2 : ℝ) ^ (-δ * |(j : ℝ)|)
              ≤ (Cstep : ℝ) * (2 / (1 - (2 : ℝ) ^ (-δ))) :=
                mul_le_mul_of_nonneg_left (sum_two_rpow_neg_abs_le hδ_pos _) (NNReal.coe_nonneg _)
            _ = (Ctot : ℝ) := by
                dsimp only [Ctot]
                conv_rhs => rw [NNReal.coe_mul, Real.coe_toNNReal _ (by positivity)]
  have hu_L2 : Tendsto (fun N : ℕ ↦ eLpNorm (u N - v) 2 volume) atTop (𝓝 0) := by
    have hterm : ∀ k : F, Tendsto (fun N : ℕ ↦
        eLpNorm (fun x ↦ (u N x k - v x k)) 2 volume) atTop (𝓝 0) := fun k ↦ by
      have hk := tendsto_L2_sum_cancelOp_comp_LP hd hα_pos hγ.measurable hf2 k.1
      refine hk.congr fun N ↦ ?_
      have hneg : (fun x ↦ u N x k - v x k) = -(fun x ↦ v x k - u N x k) := by
        ext x; simp [Pi.neg_apply]
      rw [hneg, eLpNorm_neg]
    have hsum_lim : Tendsto (fun N : ℕ ↦ ∑ k : F, eLpNorm (fun x ↦ u N x k - v x k) 2 volume)
        atTop (𝓝 0) := by
      have haux : ∀ s : Finset F,
          Tendsto (fun N : ℕ ↦ ∑ k ∈ s, eLpNorm (fun x ↦ u N x k - v x k) 2 volume)
            atTop (𝓝 0) := by
        intro s; induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          simp_rw [Finset.sum_insert ha]
          simpa only [add_zero] using (hterm a).add ih
      exact haux Finset.univ
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum_lim
      (fun _ ↦ zero_le) fun N ↦ ?_
    have hde : (u N - v) =
        ∑ k : F, fun x ↦ (u N x k - v x k) • EuclideanSpace.single k (1 : ℂ) := by
      ext x j; simp [Pi.sub_apply, Pi.single_apply]
    calc eLpNorm (u N - v) 2 volume
        ≤ ∑ k : F,
            eLpNorm (fun x ↦ (u N x k - v x k) • EuclideanSpace.single k (1 : ℂ)) 2 volume := by
          rw [hde]; exact eLpNorm_sum_le one_le_two
      _ = ∑ k : F, eLpNorm (fun x ↦ u N x k - v x k) 2 volume :=
          Finset.sum_congr rfl fun k _ ↦ eLpNorm_congr_eNorm_ae
            ((((PiLp.continuous_apply 2 _ k).comp_aestronglyMeasurable (hu_meas N)).sub
              ((PiLp.continuous_apply 2 _ k).comp_aestronglyMeasurable hv_meas)).smul_const _)
            (((PiLp.continuous_apply 2 _ k).comp_aestronglyMeasurable (hu_meas N)).sub
              ((PiLp.continuous_apply 2 _ k).comp_aestronglyMeasurable hv_meas))
            (Eventually.of_forall fun x ↦ by
              rw [← ofReal_norm, ← ofReal_norm, norm_smul, PiLp.norm_single, norm_one, mul_one])
  obtain ⟨ns, _, hns_ae⟩ :=
    (tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero hu_L2).exists_seq_tendsto_ae
  rw [eLpNorm_sq_sum_eq_toLp _ _ fun k _ ↦
    aestronglyMeasurable_curvedDyadicCancelOp α hγ.measurable k hf2.aestronglyMeasurable]
  exact eLpNorm_le_of_ae_tendsto hp0 (fun i ↦ hu_meas (ns i)) hv_meas hns_ae fun i ↦ hu_bd (ns i)

private lemma eLpNorm_curvedDyadicMaximal_le_of_cancelSq_memLp {d : ℕ} {α : Fin d → ℝ}
    (hα_pos : ∀ i, 0 < α i) {γ : ℝ → E d} (hγ : Measurable γ) {p : ℝ} (hp1 : 1 < p)
    {C₁ : ℝ≥0}
    (hC₁ : ∀ (F : Finset ℤ) (g : E d → ℂ), MemLp g 2 volume → MemLp g (ENNReal.ofReal p) volume →
      eLpNorm (fun x ↦ (∑ k ∈ F, ‖curvedDyadicCancelOp α γ k g x‖ ^ 2) ^ (1 / 2 : ℝ))
        (ENNReal.ofReal p) volume ≤ (C₁ : ℝ≥0∞) * eLpNorm g (ENNReal.ofReal p) volume) :
    ∃ B : ℝ≥0, ∀ f : E d → ℂ, MemLp f 2 volume → MemLp f (ENNReal.ofReal p) volume →
      eLpNorm (curvedDyadicMaximal γ f) (ENNReal.ofReal p) volume ≤
        (B : ℝ≥0∞) * eLpNorm f (ENNReal.ofReal p) volume := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hp_ne0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  obtain ⟨C₂, hC₂⟩ := exists_eLpNorm_sup_anisotropicGaussianConv_le (d := d) hα_pos hp1
  let B : ℝ≥0 := max (C₁ + Real.toNNReal (2 * Real.log 2) * C₂) 1
  refine ⟨B, fun f hf2 hfp ↦ ?_⟩
  let g : E d → ℂ := fun x ↦ (‖f x‖ : ℂ)
  have hg_meas : AEStronglyMeasurable g volume :=
    Complex.continuous_ofReal.comp_aestronglyMeasurable hf2.aestronglyMeasurable.norm
  have hg_norm : ∀ q : ℝ≥0∞, eLpNorm g q volume = eLpNorm f q volume := fun q ↦
    eLpNorm_congr_eNorm_ae hg_meas hf2.aestronglyMeasurable (Eventually.of_forall fun _ ↦ by
      simp only [g, eNorm_ofReal_complex (norm_nonneg _), ofReal_norm])
  have hg2 : MemLp g 2 volume := by
    change eLpNorm g 2 volume < ∞; rw [hg_norm]; exact hf2.eLpNorm_lt_top
  have hgp : MemLp g (ENNReal.ofReal p) volume := by
    change eLpNorm g (ENNReal.ofReal p) volume < ∞; rw [hg_norm]; exact hfp.eLpNorm_lt_top
  have hae_eq : ∀ᵐ x ∂volume, ∀ k : ℤ,
      ∫⁻ t in dyadicShellSet k, ‖f (x - γ t)‖ₑ / ENNReal.ofReal |t| =
        ‖curvedDyadicAbsOp γ k g x‖ₑ := by
    have hae_int : ∀ᵐ x ∂volume, ∀ k : ℤ,
        IntegrableOn (fun t : ℝ ↦ ‖f (x - γ t)‖ / |t|) (dyadicShellSet k) volume :=
      ae_all_iff.mpr fun k ↦
        (ae_integrableOn_dyadicShell_of_memLp_two hγ k hg2).mono fun _ hx ↦
          (Complex.reCLM.integrable_comp hx.2).congr
            (Eventually.of_forall fun _ ↦ by simp [g, ← Complex.ofReal_div])
    refine hae_int.mono fun x hx k ↦ ?_
    have hreal : curvedDyadicAbsOp γ k g x =
        ((∫ t in dyadicShellSet k, ‖f (x - γ t)‖ / |t| : ℝ) : ℂ) := by
      rw [curvedDyadicAbsOp_apply]
      simpa only [g, Complex.ofRealCLM_apply, Complex.ofReal_div] using
        Complex.ofRealCLM.integral_comp_comm (hx k)
    rw [hreal, eNorm_ofReal_complex (setIntegral_nonneg (measurableSet_dyadicShellSet k)
        fun _ _ ↦ div_nonneg (norm_nonneg _) (abs_nonneg _)),
      ofReal_integral_eq_lintegral_ofReal (hx k)
        (Eventually.of_forall fun _ ↦ div_nonneg (norm_nonneg _) (abs_nonneg _))]
    exact setLIntegral_congr_fun (measurableSet_dyadicShellSet k) fun t ht ↦ by
      rw [ENNReal.ofReal_div_of_pos ((zpow_pos two_pos k).trans_le ht.1), ofReal_norm]
  let M : ℕ → E d → ℝ≥0∞ := fun N x ↦
    ⨆ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
      ∫⁻ t in dyadicShellSet k, ‖f (x - γ t)‖ₑ / ENNReal.ofReal |t|
  have hM_meas : ∀ N : ℕ, AEMeasurable (M N) volume := fun _ ↦
    AEMeasurable.iSup fun k ↦ AEMeasurable.iSup fun _ ↦
      ((aestronglyMeasurable_curvedDyadicAbsOp hγ k hg_meas).eNorm).congr
        (hae_eq.mono fun _ hx ↦ (hx k).symm)
  have hM_bound : ∀ N : ℕ, eLpNorm (M N) (ENNReal.ofReal p) volume ≤
      (B : ℝ≥0∞) * eLpNorm f (ENNReal.ofReal p) volume := fun N ↦ by
    let F := Finset.Icc (-(N : ℤ)) (N : ℤ)
    let S : E d → ℝ := fun x ↦ (∑ k ∈ F, ‖curvedDyadicCancelOp α γ k g x‖ ^ 2) ^ (1 / 2 : ℝ)
    let G : E d → ℝ≥0∞ := fun x ↦ ⨆ k : ℤ, ‖anisotropicGaussianConv α k g x‖ₑ
    have hS_meas : AEStronglyMeasurable S volume :=
      (continuous_id.rpow_const (fun _ ↦ Or.inr (by norm_num))).comp_aestronglyMeasurable
        (Finset.aestronglyMeasurable_fun_sum F fun k _ ↦
          (aestronglyMeasurable_curvedDyadicCancelOp α hγ k hg_meas).norm.pow 2)
    have hG_meas : AEMeasurable G volume :=
      AEMeasurable.iSup fun k ↦ (aestronglyMeasurable_anisotropicGaussianConv α k hg_meas).eNorm
    have hlog : 0 ≤ 2 * Real.log 2 := by positivity
    have hpt : ∀ᵐ x ∂volume, M N x ≤ ‖S x‖ₑ + ENNReal.ofReal (2 * Real.log 2) * G x := by
      filter_upwards [hae_eq] with x hx
      refine iSup₂_le fun k hk ↦ ?_
      rw [hx k, show curvedDyadicAbsOp γ k g x = curvedDyadicCancelOp α γ k g x +
          ((2 * Real.log 2 : ℝ) : ℂ) * anisotropicGaussianConv α k g x by
        rw [curvedDyadicCancelOp_apply]; ring]
      have htri : ‖curvedDyadicCancelOp α γ k g x +
          ((2 * Real.log 2 : ℝ) : ℂ) * anisotropicGaussianConv α k g x‖ₑ ≤
          ‖curvedDyadicCancelOp α γ k g x‖ₑ +
            ‖((2 * Real.log 2 : ℝ) : ℂ) * anisotropicGaussianConv α k g x‖ₑ := by
        rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm,
          ← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (norm_add_le _ _)
      refine htri.trans (add_le_add ?_ ?_)
      · have hle : ‖curvedDyadicCancelOp α γ k g x‖ ≤ S x := by
          have h2 := Real.rpow_le_rpow (sq_nonneg _) (Finset.single_le_sum
            (f := fun m ↦ ‖curvedDyadicCancelOp α γ m g x‖ ^ 2) (fun _ _ ↦ sq_nonneg _) hk)
            (by norm_num : (0 : ℝ) ≤ 1 / 2)
          rwa [← Real.rpow_natCast, Nat.cast_ofNat, ← Real.rpow_mul (norm_nonneg _),
            show (2 : ℝ) * (1 / 2) = 1 by norm_num, Real.rpow_one] at h2
        rw [Real.eNorm_eq_ofReal ((norm_nonneg _).trans hle), ← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal hle
      · rw [eNorm_mul, eNorm_ofReal_complex hlog]
        exact mul_le_mul_of_nonneg_left
          (le_iSup (fun m : ℤ ↦ ‖anisotropicGaussianConv α m g x‖ₑ) k) zero_le
    have hM_le_sum : eLpNorm (M N) (ENNReal.ofReal p) volume ≤
        eLpNorm S (ENNReal.ofReal p) volume +
          ENNReal.ofReal (2 * Real.log 2) * eLpNorm G (ENNReal.ofReal p) volume := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 ENNReal.ofReal_ne_top
          (hM_meas N).aestronglyMeasurable,
        eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 ENNReal.ofReal_ne_top hS_meas,
        eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 ENNReal.ofReal_ne_top
          hG_meas.aestronglyMeasurable, ENNReal.toReal_ofReal hp0.le]
      simp_rw [eNorm_eq_self]
      calc (∫⁻ x, (M N x) ^ p) ^ (1 / p)
          ≤ (∫⁻ x, (‖S x‖ₑ + ENNReal.ofReal (2 * Real.log 2) * G x) ^ p) ^ (1 / p) :=
            ENNReal.rpow_le_rpow (lintegral_mono_ae (hpt.mono fun _ hx ↦
              ENNReal.rpow_le_rpow hx hp0.le)) (one_div_nonneg.mpr hp0.le)
        _ ≤ (∫⁻ x, ‖S x‖ₑ ^ p) ^ (1 / p) +
              (∫⁻ x, (ENNReal.ofReal (2 * Real.log 2) * G x) ^ p) ^ (1 / p) :=
            ENNReal.lintegral_Lp_add_le hS_meas.eNorm (hG_meas.const_mul _) hp1.le
        _ = (∫⁻ x, ‖S x‖ₑ ^ p) ^ (1 / p) +
              ENNReal.ofReal (2 * Real.log 2) * (∫⁻ x, (G x) ^ p) ^ (1 / p) := by
            congr 1; simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
            rw [lintegral_const_mul' _ _
                (ENNReal.rpow_ne_top_of_nonneg hp0.le ENNReal.ofReal_ne_top),
              ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hp0.le), ← ENNReal.rpow_mul,
              mul_one_div_cancel hp0.ne', ENNReal.rpow_one]
    calc eLpNorm (M N) (ENNReal.ofReal p) volume
        ≤ (C₁ : ℝ≥0∞) * eLpNorm g (ENNReal.ofReal p) volume +
            ENNReal.ofReal (2 * Real.log 2) * ((C₂ : ℝ≥0∞) * eLpNorm g (ENNReal.ofReal p) volume) :=
          hM_le_sum.trans (add_le_add (hC₁ F g hg2 hgp)
            (mul_le_mul_of_nonneg_left (hC₂ g hg_meas) zero_le))
      _ = ((C₁ + Real.toNNReal (2 * Real.log 2) * C₂ : ℝ≥0) : ℝ≥0∞) *
            eLpNorm f (ENNReal.ofReal p) volume := by
          rw [hg_norm, ← mul_assoc, ← add_mul, ENNReal.coe_add, ENNReal.coe_mul,
            show ENNReal.ofReal (2 * Real.log 2) = (Real.toNNReal (2 * Real.log 2) : ℝ≥0∞) by
              rw [← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ hlog]]
      _ ≤ (B : ℝ≥0∞) * eLpNorm f (ENNReal.ofReal p) volume :=
          mul_le_mul_of_nonneg_right (ENNReal.coe_le_coe.mpr (le_max_left _ _)) zero_le
  have hmax_eq : ∀ x, curvedDyadicMaximal γ f x = ⨆ N : ℕ, M N x := fun x ↦ le_antisymm
    (by
      rw [curvedDyadicMaximal_apply]
      refine iSup_le fun k ↦ le_iSup_of_le k.natAbs (le_iSup₂_of_le k ?_ le_rfl)
      simp only [Finset.mem_Icc]
      have h1 := neg_abs_le k; have h2 := le_abs_self k
      rw [← Int.natCast_natAbs] at h1 h2; exact ⟨h1, h2⟩)
    (iSup_le fun _ ↦ iSup₂_le fun k _ ↦ by
      rw [curvedDyadicMaximal_apply]
      exact le_iSup (fun m : ℤ ↦ ∫⁻ t in dyadicShellSet m, ‖f (x - γ t)‖ₑ / ENNReal.ofReal |t|) k)
  have hlint_eq : ∫⁻ x : E d, (curvedDyadicMaximal γ f x) ^ p =
      ⨆ N : ℕ, ∫⁻ x : E d, (M N x) ^ p := by
    simp_rw [show ∀ x : E d, (curvedDyadicMaximal γ f x) ^ p = ⨆ N : ℕ, (M N x) ^ p from
      fun x ↦ by rw [hmax_eq x, iSup_rpow_eq_rpow_iSup _ hp0]]
    exact lintegral_iSup' (fun N ↦ (hM_meas N).pow_const p) (Eventually.of_forall fun _ _ _ hab ↦
      ENNReal.rpow_le_rpow (iSup₂_le fun k hk ↦ le_iSup₂_of_le k (Finset.mem_Icc.mpr (by
        simp only [Finset.mem_Icc] at hk; omega)) le_rfl) hp0.le)
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 ENNReal.ofReal_ne_top
      (aemeasurable_curvedDyadicMaximal hγ hf2.aestronglyMeasurable).aestronglyMeasurable,
    ENNReal.toReal_ofReal hp0.le]
  simp_rw [eNorm_eq_self]; rw [hlint_eq]
  have hsup_le : (⨆ N : ℕ, ∫⁻ x : E d, (M N x) ^ p) ≤
      ((B : ℝ≥0∞) * eLpNorm f (ENNReal.ofReal p) volume) ^ p := iSup_le fun N ↦ by
    have hN := hM_bound N
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 ENNReal.ofReal_ne_top
        (hM_meas N).aestronglyMeasurable, ENNReal.toReal_ofReal hp0.le] at hN
    simp_rw [eNorm_eq_self] at hN
    have hpow := ENNReal.rpow_le_rpow hN hp0.le
    rwa [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one] at hpow
  calc (⨆ N : ℕ, ∫⁻ x, (M N x) ^ p) ^ (1 / p)
      ≤ (((B : ℝ≥0∞) * eLpNorm f (ENNReal.ofReal p) volume) ^ p) ^ (1 / p) :=
        ENNReal.rpow_le_rpow hsup_le (one_div_nonneg.mpr hp0.le)
    _ = (B : ℝ≥0∞) * eLpNorm f (ENNReal.ofReal p) volume := by
        rw [← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one]

private lemma eLpNorm_curvedDyadicMaximal_extend_all {d : ℕ} {γ : ℝ → E d} (hγ : Measurable γ)
    {p : ℝ} (hp1 : 1 < p) {B : ℝ≥0}
    (hB : ∀ g : E d → ℂ, MemLp g 2 volume → MemLp g (ENNReal.ofReal p) volume →
      eLpNorm (curvedDyadicMaximal γ g) (ENNReal.ofReal p) volume ≤
        (B : ℝ≥0∞) * eLpNorm g (ENNReal.ofReal p) volume) :
    ∀ f : E d → ℂ, AEStronglyMeasurable f volume →
      eLpNorm (curvedDyadicMaximal γ f) (ENNReal.ofReal p) volume ≤
        (B : ℝ≥0∞) * eLpNorm f (ENNReal.ofReal p) volume := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hp_ne0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  intro f hf
  let f₀ : E d → ℂ := hf.mk f
  have hf₀_sm : StronglyMeasurable f₀ := hf.stronglyMeasurable_mk
  have hff₀ : f =ᵐ[volume] f₀ := hf.ae_eq_mk
  rw [eLpNorm_congr_ae (curvedDyadicMaximal_ae_congr hγ hff₀), eLpNorm_congr_ae hff₀]
  let g : ℕ → E d → ℂ := fun n x ↦
    if ‖x‖ ≤ (n : ℝ) then ((min ‖f₀ x‖ (n : ℝ) : ℝ) : ℂ) else 0
  have hg_sm : ∀ n, StronglyMeasurable (g n) := fun n ↦ by
    refine StronglyMeasurable.ite (isClosed_le continuous_norm continuous_const).measurableSet ?_
      stronglyMeasurable_const
    exact Complex.continuous_ofReal.comp_stronglyMeasurable
      (hf₀_sm.norm.inf stronglyMeasurable_const)
  have hg_enorm_le : ∀ n x, ‖g n x‖ₑ ≤ ‖f₀ x‖ₑ := fun n x ↦ by
    dsimp [g]; split_ifs
    · rw [eNorm_ofReal_complex (le_min (norm_nonneg _) (Nat.cast_nonneg n)), ← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (min_le_left _ _)
    · simp
  have hg_mono : ∀ {m n}, m ≤ n → ∀ x, ‖g m x‖ₑ ≤ ‖g n x‖ₑ := fun {m n} hmn x ↦ by
    dsimp [g]
    by_cases hxm : ‖x‖ ≤ (m : ℝ)
    · have hxn : ‖x‖ ≤ (n : ℝ) := hxm.trans (Nat.cast_le.mpr hmn)
      simp only [hxm, hxn, ↓reduceIte,
        eNorm_ofReal_complex (le_min (norm_nonneg _) (Nat.cast_nonneg m)),
        eNorm_ofReal_complex (le_min (norm_nonneg _) (Nat.cast_nonneg n))]
      exact ENNReal.ofReal_le_ofReal (min_le_min_left _ (Nat.cast_le.mpr hmn))
    · simp only [hxm, ↓reduceIte, eNorm_zero, zero_le]
  have hg_iSup : ∀ x, (⨆ n : ℕ, ‖g n x‖ₑ) = ‖f₀ x‖ₑ := fun x ↦ le_antisymm
    (iSup_le fun n ↦ hg_enorm_le n x) (by
      obtain ⟨N, hN⟩ := exists_nat_ge (max ‖x‖ ‖f₀ x‖)
      refine le_trans ?_ (le_iSup (fun n ↦ ‖g n x‖ₑ) N)
      have hxN : ‖x‖ ≤ (N : ℝ) := (le_max_left _ _).trans hN
      have hfN : ‖f₀ x‖ ≤ (N : ℝ) := (le_max_right _ _).trans hN
      simp only [g, hxN, ↓reduceIte, min_eq_left hfN, eNorm_ofReal_complex (norm_nonneg _),
        ofReal_norm, le_rfl])
  have hg_memLp : ∀ (n : ℕ) {q : ℝ} (hq : 0 < q), MemLp (g n) (ENNReal.ofReal q) volume := by
    intro n q hq
    change eLpNorm (g n) (ENNReal.ofReal q) volume < ∞
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hq).ne'
      ENNReal.ofReal_ne_top (hg_sm n).aestronglyMeasurable, ENNReal.toReal_ofReal hq.le]
    refine ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.mpr hq.le) (ne_of_lt ?_)
    have hle : ∫⁻ x : E d, ‖g n x‖ₑ ^ q ≤
        ∫⁻ x : E d, (Metric.closedBall (0 : E d) (n : ℝ)).indicator
          (fun _ ↦ ENNReal.ofReal (n : ℝ) ^ q) x := by
      refine lintegral_mono fun x ↦ ?_
      dsimp [g]; by_cases hx : ‖x‖ ≤ (n : ℝ)
      · have hmem : x ∈ Metric.closedBall (0 : E d) (n : ℝ) := by simpa [dist_zero_right] using hx
        simp only [hx, ↓reduceIte, indicator_of_mem hmem,
          eNorm_ofReal_complex (le_min (norm_nonneg _) (Nat.cast_nonneg n))]
        exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (min_le_right _ _)) hq.le
      · simp only [hx, ↓reduceIte, eNorm_zero, ENNReal.zero_rpow_of_pos hq, zero_le]
    refine hle.trans_lt ?_
    rw [lintegral_indicator measurableSet_closedBall, setLIntegral_const]
    exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hq.le ENNReal.ofReal_ne_top)
      measure_closedBall_lt_top
  have hmax_iSup : ∀ x : E d,
      curvedDyadicMaximal γ f₀ x = ⨆ n : ℕ, curvedDyadicMaximal γ (g n) x := fun x ↦ by
    simp_rw [curvedDyadicMaximal_apply]
    rw [iSup_comm]
    refine iSup_congr fun k ↦ ?_
    have hpt_k : ∀ t : ℝ, ‖f₀ (x - γ t)‖ₑ / ENNReal.ofReal |t| =
        ⨆ n : ℕ, ‖g n (x - γ t)‖ₑ / ENNReal.ofReal |t| := fun t ↦ by
      rw [← hg_iSup (x - γ t)]; simp_rw [div_eq_mul_inv, ENNReal.iSup_mul]
    simp_rw [hpt_k]
    exact lintegral_iSup (f := fun n t ↦ ‖g n (x - γ t)‖ₑ / ENNReal.ofReal |t|)
      (fun n ↦ (((hg_sm n).measurable.comp (measurable_const.sub hγ)).eNorm).div
        (ENNReal.measurable_ofReal.comp continuous_abs.measurable))
      (fun m n hmn t ↦ ENNReal.div_le_div_right (hg_mono hmn _) _)
  have hmax_mono : ∀ {m n}, m ≤ n → ∀ x,
      curvedDyadicMaximal γ (g m) x ≤ curvedDyadicMaximal γ (g n) x := fun hmn x ↦ by
    simp_rw [curvedDyadicMaximal_apply]
    exact iSup_mono fun k ↦ lintegral_mono fun t ↦ ENNReal.div_le_div_right (hg_mono hmn _) _
  have hlint : ∫⁻ x : E d, (curvedDyadicMaximal γ f₀ x) ^ p =
      ⨆ n : ℕ, ∫⁻ x : E d, (curvedDyadicMaximal γ (g n) x) ^ p := by
    simp_rw [show ∀ x : E d, (curvedDyadicMaximal γ f₀ x) ^ p =
        ⨆ n : ℕ, (curvedDyadicMaximal γ (g n) x) ^ p from
      fun x ↦ by rw [hmax_iSup x, iSup_rpow_eq_rpow_iSup _ hp0]]
    exact lintegral_iSup'
      (fun n ↦ (aemeasurable_curvedDyadicMaximal hγ (hg_sm n).aestronglyMeasurable).pow_const p)
      (Eventually.of_forall fun _ _ _ hmn ↦ ENNReal.rpow_le_rpow (hmax_mono hmn _) hp0.le)
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 ENNReal.ofReal_ne_top
      (aemeasurable_curvedDyadicMaximal hγ hf₀_sm.aestronglyMeasurable).aestronglyMeasurable,
    ENNReal.toReal_ofReal hp0.le]
  simp_rw [eNorm_eq_self]; rw [hlint]
  have hsup_le : (⨆ n : ℕ, ∫⁻ x : E d, (curvedDyadicMaximal γ (g n) x) ^ p) ≤
      ((B : ℝ≥0∞) * eLpNorm f₀ (ENNReal.ofReal p) volume) ^ p := iSup_le fun n ↦ by
    have hn2 : MemLp (g n) 2 volume := by
      simpa only [ENNReal.ofReal_ofNat] using hg_memLp n two_pos
    have hbd := (hB (g n) hn2 (hg_memLp n hp0)).trans
      (mul_le_mul_of_nonneg_left (eLpNorm_mono_eNorm (hg_sm n).aestronglyMeasurable
        (hg_enorm_le n)) zero_le)
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 ENNReal.ofReal_ne_top
        (aemeasurable_curvedDyadicMaximal hγ (hg_sm n).aestronglyMeasurable).aestronglyMeasurable,
      ENNReal.toReal_ofReal hp0.le] at hbd
    simp_rw [eNorm_eq_self] at hbd
    have hpow := ENNReal.rpow_le_rpow hbd hp0.le
    rwa [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one] at hpow
  calc (⨆ n : ℕ, ∫⁻ x, (curvedDyadicMaximal γ (g n) x) ^ p) ^ (1 / p)
      ≤ (((B : ℝ≥0∞) * eLpNorm f₀ (ENNReal.ofReal p) volume) ^ p) ^ (1 / p) :=
        ENNReal.rpow_le_rpow hsup_le (one_div_nonneg.mpr hp0.le)
    _ = (B : ℝ≥0∞) * eLpNorm f₀ (ENNReal.ofReal p) volume := by
        rw [← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one]

private lemma exists_eLpNorm_curvedDyadicMaximal_step {d : ℕ} (hd : 0 < d) {α : Fin d → ℝ}
    (hα_gt : ∀ i, 1 < α i) {γ : ℝ → E d} (hγ : IsHomogeneousCurve α γ)
    {q₀ : ℝ} (hq₀ : 1 < q₀) {B : ℝ≥0}
    (hmax : ∀ g : E d → ℂ, AEStronglyMeasurable g volume →
      eLpNorm (curvedDyadicMaximal γ g) (ENNReal.ofReal q₀) volume ≤
        (B : ℝ≥0∞) * eLpNorm g (ENNReal.ofReal q₀) volume)
    {p : ℝ} (hp_gt : 2 * q₀ / (q₀ + 1) < p) (hp_lt : p < 2) :
    ∃ B' : ℝ≥0, ∀ f : E d → ℂ, AEStronglyMeasurable f volume →
      eLpNorm (curvedDyadicMaximal γ f) (ENNReal.ofReal p) volume ≤
        (B' : ℝ≥0∞) * eLpNorm f (ENNReal.ofReal p) volume := by
  have hα_pos : ∀ i, 0 < α i := ((isHomogeneousCurve_iff α γ).mp hγ).1
  have hr1 : 1 < 2 * q₀ / (q₀ + 1) := by rw [one_lt_div (by linarith)]; linarith
  have hp1 : 1 < p := hr1.trans hp_gt
  obtain ⟨C₁, hC₁⟩ := exists_eLpNorm_sq_cancelOp_le_of_maximal hd hα_gt hγ hq₀ hmax hp_gt hp_lt
  obtain ⟨B', hB'⟩ :=
    eLpNorm_curvedDyadicMaximal_le_of_cancelSq_memLp hα_pos hγ.measurable hp1 hC₁
  exact ⟨B', eLpNorm_curvedDyadicMaximal_extend_all hγ.measurable hp1 hB'⟩

private def bootstrapExp (n : ℕ) : ℝ := (1 - (1 / 2 : ℝ) * (3 / 4 : ℝ) ^ n)⁻¹

private lemma bootstrapExp_bounds (n : ℕ) :
    1 < bootstrapExp n ∧ bootstrapExp n ≤ 2 := by
  have hpow_pos : (0 : ℝ) < (3 / 4 : ℝ) ^ n := by positivity
  have hpow_le : (3 / 4 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hden_pos : 0 < 1 - (1 / 2 : ℝ) * (3 / 4 : ℝ) ^ n := by linarith
  refine ⟨?_, ?_⟩
  · dsimp [bootstrapExp]; exact one_lt_inv₀ hden_pos |>.mpr (by linarith)
  · dsimp [bootstrapExp]; rw [inv_le_comm₀ hden_pos two_pos]; linarith

private lemma bootstrapExp_step_lt (n : ℕ) :
    2 * bootstrapExp n / (bootstrapExp n + 1) < bootstrapExp (n + 1) ∧
      bootstrapExp (n + 1) < 2 := by
  let x : ℝ := (1 / 2 : ℝ) * (3 / 4 : ℝ) ^ n
  have hx_pos : 0 < x := by positivity
  have hx_le : x ≤ 1 / 2 := by
    have : (3 / 4 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    dsimp [x]; linarith
  have hqn : bootstrapExp n = (1 - x)⁻¹ := rfl
  have hqn1 : bootstrapExp (n + 1) = (1 - (3 / 4 : ℝ) * x)⁻¹ := by
    dsimp [bootstrapExp, x]; rw [pow_succ]; ring_nf
  have hden1 : 0 < 1 - x := by linarith
  have hden2 : 0 < 1 - (3 / 4 : ℝ) * x := by linarith
  have hden3 : 0 < 2 - x := by linarith
  have hlt1 : 2 * (1 - x)⁻¹ / ((1 - x)⁻¹ + 1) < (1 - (3 / 4 : ℝ) * x)⁻¹ := by
    have hrew : 2 * (1 - x)⁻¹ / ((1 - x)⁻¹ + 1) = 2 / (2 - x) := by
      field_simp [hden1.ne']; ring
    rw [hrew, div_lt_iff₀ hden3, inv_eq_one_div, one_div_mul_eq_div, lt_div_iff₀ hden2]
    nlinarith
  have hlt2 : (1 - (3 / 4 : ℝ) * x)⁻¹ < 2 := by
    rw [inv_lt_comm₀ hden2 two_pos]; linarith
  exact ⟨by rw [hqn, hqn1]; exact hlt1, by rw [hqn1]; exact hlt2⟩

/-- **$L^p$ boundedness of the curved dyadic maximal operator ($1 < p \le 2$)** along a homogeneous
power curve $\gamma$ with exponents $\alpha_i > 1$, obtained by the Duoandikoetxea–Rubio de Francia
bootstrap from the $L^2$ base case. -/
theorem exists_eLpNorm_curvedDyadicMaximal_le {d : ℕ} (hd : 0 < d) {α : Fin d → ℝ}
    (hα_gt : ∀ i, 1 < α i) {γ : ℝ → EuclideanSpace ℝ (Fin d)} (hγ : IsHomogeneousCurve α γ)
    {p : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) :
    ∃ B : ℝ≥0, ∀ f : EuclideanSpace ℝ (Fin d) → ℂ, AEStronglyMeasurable f volume →
      eLpNorm (curvedDyadicMaximal γ f) (ENNReal.ofReal p) volume ≤
        (B : ℝ≥0∞) * eLpNorm f (ENNReal.ofReal p) volume := by
  rcases eq_or_lt_of_le hp2 with rfl | hp_lt
  · simpa only [ENNReal.ofReal_ofNat] using exists_eLpNorm_curvedDyadicMaximal_two_le hd hα_gt hγ
  have hseq : ∀ n : ℕ, ∃ B : ℝ≥0, ∀ f : E d → ℂ, AEStronglyMeasurable f volume →
      eLpNorm (curvedDyadicMaximal γ f) (ENNReal.ofReal (bootstrapExp n)) volume ≤
        (B : ℝ≥0∞) * eLpNorm f (ENNReal.ofReal (bootstrapExp n)) volume := by
    intro n
    induction n with
    | zero =>
      rw [show bootstrapExp 0 = 2 by norm_num [bootstrapExp], ENNReal.ofReal_ofNat]
      exact exists_eLpNorm_curvedDyadicMaximal_two_le hd hα_gt hγ
    | succ n ih =>
      obtain ⟨B, hB⟩ := ih
      exact exists_eLpNorm_curvedDyadicMaximal_step hd hα_gt hγ (bootstrapExp_bounds n).1
        hB (bootstrapExp_step_lt n).1 (bootstrapExp_step_lt n).2
  have hlim : Tendsto bootstrapExp atTop (𝓝 1) := by
    have hden : Tendsto (fun n : ℕ ↦ 1 - (1 / 2 : ℝ) * (3 / 4 : ℝ) ^ n) atTop (𝓝 1) := by
      simpa only [mul_zero, sub_zero] using
        tendsto_const_nhds.sub
          ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul
            (1 / 2 : ℝ))
    have hinv : Tendsto (fun n : ℕ ↦ (1 - (1 / 2 : ℝ) * (3 / 4 : ℝ) ^ n)⁻¹) atTop (𝓝 1) := by
      simpa only [inv_one] using hden.inv₀ one_ne_zero
    exact hinv
  obtain ⟨N, hN⟩ := (hlim.eventually (gt_mem_nhds hp1)).exists
  obtain ⟨B, hB⟩ := hseq N
  have hqN_lt : 2 * bootstrapExp N / (bootstrapExp N + 1) < bootstrapExp N := by
    have h1 := (bootstrapExp_bounds N).1
    rw [div_lt_iff₀ (by linarith)]; nlinarith
  exact exists_eLpNorm_curvedDyadicMaximal_step hd hα_gt hγ (bootstrapExp_bounds N).1
    hB (hqN_lt.trans hN) hp_lt

end MaximalBootstrap

/-! ### 3. Double Littlewood–Paley Singular Integral Bound for $1 < q < \infty$ -/
section SingularIntegral

private lemma eLpNorm_doubleLP_curvedDyadicOp_Lr {d : ℕ} {α : Fin d → ℝ}
    (hα_pos : ∀ i, 0 < α i) {γ : ℝ → E d} (hγ : Measurable γ) {r : ℝ} (hr1 : 1 < r) {Cv : ℝ≥0}
    (hvec : ∀ (F : Finset ℤ) (g : ℤ → E d → ℂ), (∀ k ∈ F, AEStronglyMeasurable (g k) volume) →
      eLpNorm (fun x ↦ (∑ k ∈ F, ‖curvedDyadicOp γ k (g k) x‖ ^ 2) ^ (1 / 2 : ℝ))
        (ENNReal.ofReal r) volume ≤
        (Cv : ℝ≥0∞) * eLpNorm (fun x ↦ (∑ k ∈ F, ‖g k x‖ ^ 2) ^ (1 / 2 : ℝ))
          (ENNReal.ofReal r) volume) :
    ∃ M₁ : ℝ≥0, ∀ (a b : ℤ) (F : Finset ℤ) (f : E d → ℂ),
      MemLp f (ENNReal.ofReal r) volume →
      eLpNorm (fun x ↦ ∑ k ∈ F,
          anisotropicLP α (k + a) (curvedDyadicOp γ k (anisotropicLP α (k + b) f)) x)
        (ENNReal.ofReal r) volume ≤ (M₁ : ℝ≥0∞) * eLpNorm f (ENNReal.ofReal r) volume := by
  have hr0 : 0 < r := zero_lt_one.trans hr1
  have hr1_enn : (1 : ℝ≥0∞) ≤ ENNReal.ofReal r := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hr1.le
  set r' : ℝ := r / (r - 1)
  have hr'1 : 1 < r' := by dsimp [r']; rw [one_lt_div (sub_pos.mpr hr1)]; linarith
  have hr'0 : 0 < r' := zero_lt_one.trans hr'1
  have hr'1_enn : (1 : ℝ≥0∞) ≤ ENNReal.ofReal r' := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hr'1.le
  have hrr : r.HolderConjugate r' :=
    Real.holderConjugate_iff.mpr ⟨hr1, by dsimp [r']; field_simp [(sub_pos.mpr hr1).ne']; ring⟩
  have hrr_enn : (ENNReal.ofReal r).HolderConjugate (ENNReal.ofReal r') :=
    ennreal_holderConjugate_ofReal hr0 hr'0 hrr
  obtain ⟨Clp_r, hClp_r⟩ := exists_eLpNorm_anisotropicLPSquare_le (d := d) hα_pos hr1
  obtain ⟨Clp_r', hClp_r'⟩ := exists_eLpNorm_anisotropicLPSquare_le (d := d) hα_pos hr'1
  refine ⟨Cv * Clp_r * Clp_r', fun a b F f hf ↦ ?_⟩
  let u : ℤ → E d → ℂ := fun k ↦ curvedDyadicOp γ k (anisotropicLP α (k + b) f)
  have hPb_mem : ∀ k : ℤ, MemLp (anisotropicLP α (k + b) f) (ENNReal.ofReal r) volume := fun k ↦
    (eLpNorm_anisotropicLP_le α (k + b) hr1_enn hf.aestronglyMeasurable).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofNat_lt_top hf.eLpNorm_lt_top)
  have hu_mem : ∀ k : ℤ, MemLp (u k) (ENNReal.ofReal r) volume := fun k ↦
    (eLpNorm_curvedDyadicOp_le hγ k hr1_enn (hPb_mem k).aestronglyMeasurable).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hPb_mem k).eLpNorm_lt_top)
  have hterm_mem : ∀ k : ℤ, MemLp (anisotropicLP α (k + a) (u k)) (ENNReal.ofReal r) volume :=
    fun k ↦ (eLpNorm_anisotropicLP_le α (k + a) hr1_enn (hu_mem k).aestronglyMeasurable).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofNat_lt_top (hu_mem k).eLpNorm_lt_top)
  have hsum_mem : MemLp (fun x ↦ ∑ k ∈ F, anisotropicLP α (k + a) (u k) x)
      (ENNReal.ofReal r) volume := by
    have hmem : ∀ s : Finset ℤ,
        MemLp (fun x ↦ ∑ k ∈ s, anisotropicLP α (k + a) (u k) x) (ENNReal.ofReal r) volume := by
      intro s; induction s using Finset.induction_on with
      | empty => simp
      | insert k s hk ih =>
        simp_rw [Finset.sum_insert hk]; exact (hterm_mem k).add ih
    exact hmem F
  refine hsum_mem.eLpNorm_le_of_forall_enorm_integral_mul_le_of_ne_top (q' := ENNReal.ofReal r')
    ENNReal.ofReal_ne_top fun g hg ↦ ?_
  have hPa_mem : ∀ k : ℤ, MemLp (anisotropicLP α (k + a) g) (ENNReal.ofReal r') volume := fun k ↦
    (eLpNorm_anisotropicLP_le α (k + a) hr'1_enn hg.aestronglyMeasurable).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofNat_lt_top hg.eLpNorm_lt_top)
  have hint_sum : ∀ (s : Finset ℤ) (φ : ℤ → E d → ℂ), (∀ k ∈ s, Integrable (φ k) volume) →
      Integrable (fun x ↦ ∑ k ∈ s, φ k x) volume ∧
        ∫ x : E d, (∑ k ∈ s, φ k x) = ∑ k ∈ s, ∫ x : E d, φ k x := by
    intro s φ; induction s using Finset.induction_on with
    | empty => intro _; simp
    | insert k s hk ih =>
      intro hφ
      have ⟨hs_int, hs_eq⟩ := ih fun j hj ↦ hφ j (Finset.mem_insert_of_mem hj)
      have hk_int := hφ k (Finset.mem_insert_self k s)
      simp_rw [Finset.sum_insert hk]
      exact ⟨hk_int.add hs_int, (integral_add hk_int hs_int).trans (by rw [hs_eq])⟩
  have hint_eq : ∫ x : E d, (∑ k ∈ F, anisotropicLP α (k + a) (u k) x) * g x =
      ∫ x : E d, ∑ k ∈ F, u k x * anisotropicLP α (k + a) g x := by
    simp_rw [Finset.sum_mul]
    rw [(hint_sum F (fun k x ↦ anisotropicLP α (k + a) (u k) x * g x)
          fun k _ ↦ (hterm_mem k).integrable_mul hg).2,
      (hint_sum F (fun k x ↦ u k x * anisotropicLP α (k + a) g x)
          fun k _ ↦ (hu_mem k).integrable_mul (hPa_mem k)).2]
    exact Finset.sum_congr rfl fun k _ ↦
      integral_mul_anisotropicLP α (k + a) hrr_enn (hu_mem k) hg
  let Su : E d → ℝ := fun x ↦ (∑ k ∈ F, ‖u k x‖ ^ 2) ^ (1 / 2 : ℝ)
  let Sg : E d → ℝ := fun x ↦ (∑ k ∈ F, ‖anisotropicLP α (k + a) g x‖ ^ 2) ^ (1 / 2 : ℝ)
  have hSu_meas : AEStronglyMeasurable Su volume :=
    (continuous_id.rpow_const (fun _ ↦ Or.inr (by norm_num))).comp_aestronglyMeasurable
      (Finset.aestronglyMeasurable_fun_sum F fun k _ ↦ (hu_mem k).aestronglyMeasurable.norm.pow 2)
  have hSg_meas : AEStronglyMeasurable Sg volume :=
    (continuous_id.rpow_const (fun _ ↦ Or.inr (by norm_num))).comp_aestronglyMeasurable
      (Finset.aestronglyMeasurable_fun_sum F fun k _ ↦ (hPa_mem k).aestronglyMeasurable.norm.pow 2)
  have hpt : ∀ x : E d, ‖∑ k ∈ F, u k x * anisotropicLP α (k + a) g x‖ₑ ≤ ‖Su x‖ₑ * ‖Sg x‖ₑ := by
    intro x
    rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm,
      Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc ‖∑ k ∈ F, u k x * anisotropicLP α (k + a) g x‖
        ≤ ∑ k ∈ F, ‖u k x‖ * ‖anisotropicLP α (k + a) g x‖ :=
          (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun _ _ ↦ norm_mul _ _)
      _ ≤ Su x * Sg x := by
          dsimp [Su, Sg]; rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
          exact Real.sum_mul_le_sqrt_mul_sqrt F (fun k ↦ ‖u k x‖)
            (fun k ↦ ‖anisotropicLP α (k + a) g x‖)
  have hhold : ∫⁻ x : E d, ‖Su x‖ₑ * ‖Sg x‖ₑ ≤
      eLpNorm Su (ENNReal.ofReal r) volume * eLpNorm Sg (ENNReal.ofReal r') volume := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hr0).ne'
        ENNReal.ofReal_ne_top hSu_meas,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hr'0).ne'
        ENNReal.ofReal_ne_top hSg_meas,
      ENNReal.toReal_ofReal hr0.le, ENNReal.toReal_ofReal hr'0.le]
    exact ENNReal.lintegral_mul_le_Lp_mul_Lq volume hrr hSu_meas.eNorm hSg_meas.eNorm
  have hSu_bd : eLpNorm Su (ENNReal.ofReal r) volume ≤
      ((Cv * Clp_r : ℝ≥0) : ℝ≥0∞) * eLpNorm f (ENNReal.ofReal r) volume := by
    have h1 := hvec F (fun k ↦ anisotropicLP α (k + b) f)
      (fun k _ ↦ (hPb_mem k).aestronglyMeasurable)
    have h2 : eLpNorm (fun x ↦ (∑ k ∈ F, ‖anisotropicLP α (k + b) f x‖ ^ 2) ^ (1 / 2 : ℝ))
        (ENNReal.ofReal r) volume ≤ (Clp_r : ℝ≥0∞) * eLpNorm f (ENNReal.ofReal r) volume := by
      have hrew : ∀ x : E d, ∑ k ∈ F, ‖anisotropicLP α (k + b) f x‖ ^ 2 =
          ∑ m ∈ F.image (· + b), ‖anisotropicLP α m f x‖ ^ 2 := fun x ↦
        (Finset.sum_image (f := fun m ↦ ‖anisotropicLP α m f x‖ ^ 2)
          fun _ _ _ _ h ↦ add_right_cancel h).symm
      simp_rw [hrew]; exact hClp_r (F.image (· + b)) f hf.aestronglyMeasurable
    calc eLpNorm Su (ENNReal.ofReal r) volume
        ≤ (Cv : ℝ≥0∞) * ((Clp_r : ℝ≥0∞) * eLpNorm f (ENNReal.ofReal r) volume) :=
          h1.trans (mul_le_mul_of_nonneg_left h2 zero_le)
      _ = ((Cv * Clp_r : ℝ≥0) : ℝ≥0∞) * eLpNorm f (ENNReal.ofReal r) volume := by
          rw [← mul_assoc, ENNReal.coe_mul]
  have hSg_bd : eLpNorm Sg (ENNReal.ofReal r') volume ≤
      (Clp_r' : ℝ≥0∞) * eLpNorm g (ENNReal.ofReal r') volume := by
    have hrew : ∀ x : E d, ∑ k ∈ F, ‖anisotropicLP α (k + a) g x‖ ^ 2 =
        ∑ m ∈ F.image (· + a), ‖anisotropicLP α m g x‖ ^ 2 := fun x ↦
      (Finset.sum_image (f := fun m ↦ ‖anisotropicLP α m g x‖ ^ 2)
        fun _ _ _ _ h ↦ add_right_cancel h).symm
    dsimp [Sg]; simp_rw [hrew]; exact hClp_r' (F.image (· + a)) g hg.aestronglyMeasurable
  calc ‖∫ x : E d, (∑ k ∈ F, anisotropicLP α (k + a) (u k) x) * g x‖ₑ
      = ‖∫ x : E d, ∑ k ∈ F, u k x * anisotropicLP α (k + a) g x‖ₑ := by rw [hint_eq]
    _ ≤ ∫⁻ x : E d, ‖∑ k ∈ F, u k x * anisotropicLP α (k + a) g x‖ₑ :=
        eNorm_integral_le_lintegral_eNorm _
    _ ≤ ∫⁻ x : E d, ‖Su x‖ₑ * ‖Sg x‖ₑ := lintegral_mono hpt
    _ ≤ eLpNorm Su (ENNReal.ofReal r) volume * eLpNorm Sg (ENNReal.ofReal r') volume := hhold
    _ ≤ (((Cv * Clp_r : ℝ≥0) : ℝ≥0∞) * eLpNorm f (ENNReal.ofReal r) volume) *
          ((Clp_r' : ℝ≥0∞) * eLpNorm g (ENNReal.ofReal r') volume) :=
        mul_le_mul' hSu_bd hSg_bd
    _ = (((Cv * Clp_r * Clp_r' : ℝ≥0) : ℝ≥0∞) * eLpNorm f (ENNReal.ofReal r) volume) *
          eLpNorm g (ENNReal.ofReal r') volume := by
        rw [ENNReal.coe_mul, ENNReal.coe_mul, ENNReal.coe_mul]; ring

private lemma exists_eLpNorm_sum_curvedDyadicOp_le_of_ne_two {d : ℕ} (hd : 0 < d) {α : Fin d → ℝ}
    (hα_gt : ∀ i, 1 < α i) {γ : ℝ → E d} (hγ : IsHomogeneousCurve α γ)
    {q : ℝ} (hq1 : 1 < q) (hq2 : q ≠ 2) :
    ∃ C : ℝ≥0, ∀ (F : Finset ℤ) (f : E d → ℂ),
      MemLp f 2 volume → MemLp f (ENNReal.ofReal q) volume →
      eLpNorm (fun x ↦ ∑ k ∈ F, curvedDyadicOp γ k f x) (ENNReal.ofReal q) volume ≤
        (C : ℝ≥0∞) * eLpNorm f (ENNReal.ofReal q) volume := by
  have hα_pos : ∀ i, 0 < α i := ((isHomogeneousCurve_iff α γ).mp hγ).1
  have hq0 : 0 < q := zero_lt_one.trans hq1
  have hq1_enn : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hq1.le
  have hex_r : ∃ r : ℝ, 1 < r ∧ ((r < q ∧ q < 2) ∨ (2 < q ∧ q < r)) ∧
      ∃ Cv : ℝ≥0, ∀ (F : Finset ℤ) (g : ℤ → E d → ℂ),
        (∀ k ∈ F, AEStronglyMeasurable (g k) volume) →
        eLpNorm (fun x ↦ (∑ k ∈ F, ‖curvedDyadicOp γ k (g k) x‖ ^ 2) ^ (1 / 2 : ℝ))
          (ENNReal.ofReal r) volume ≤
          (Cv : ℝ≥0∞) * eLpNorm (fun x ↦ (∑ k ∈ F, ‖g k x‖ ^ 2) ^ (1 / 2 : ℝ))
            (ENNReal.ofReal r) volume := by
    rcases lt_or_gt_of_ne hq2 with hq_lt | hq_gt
    · set r : ℝ := (1 + min q (4 / 3)) / 2
      have hmin_gt : 1 < min q (4 / 3) := lt_min hq1 (by norm_num)
      have hr1 : 1 < r := by dsimp [r]; linarith
      have hr_lt_min : r < min q (4 / 3) := by dsimp [r]; linarith
      have hr_lt_q : r < q := hr_lt_min.trans_le (min_le_left _ _)
      have hr_lt_43 : r < 4 / 3 := hr_lt_min.trans_le (min_le_right _ _)
      set q₀ : ℝ := r / (2 - r)
      have hq₀1 : 1 < q₀ := by dsimp [q₀]; rw [one_lt_div (by linarith)]; linarith
      have hq₀2 : q₀ ≤ 2 := by dsimp [q₀]; rw [div_le_iff₀ (by linarith)]; linarith
      have hr_eq : 2 * q₀ / (q₀ + 1) = r := by
        dsimp [q₀]; field_simp [(by linarith : 2 - r ≠ 0)]; ring
      obtain ⟨B, hB⟩ := exists_eLpNorm_curvedDyadicMaximal_le hd hα_gt hγ hq₀1 hq₀2
      refine ⟨r, hr1, Or.inl ⟨hr_lt_q, hq_lt⟩, Real.toNNReal (Real.sqrt (2 * Real.log 2 * B)),
        fun F g hg ↦ ?_⟩
      simpa only [hr_eq] using eLpNorm_sq_curvedDyadicOp_le_of_maximal_lt_two hγ.measurable
        hq₀1 hB F g hg
    · set r : ℝ := max (q + 1) 5
      have hr_gt_q : q < r := (lt_add_one q).trans_le (le_max_left _ _)
      have hr_gt_4 : 4 < r := (by norm_num : (4 : ℝ) < 5).trans_le (le_max_right _ _)
      have hr1 : 1 < r := by linarith
      set q₀ : ℝ := r / (r - 2)
      have hq₀1 : 1 < q₀ := by dsimp [q₀]; rw [one_lt_div (by linarith)]; linarith
      have hq₀2 : q₀ ≤ 2 := by dsimp [q₀]; rw [div_le_iff₀ (by linarith)]; linarith
      have hr_eq : 2 * q₀ / (q₀ - 1) = r := by
        dsimp [q₀]; field_simp [(by linarith : r - 2 ≠ 0)]; ring
      obtain ⟨B, hB⟩ := exists_eLpNorm_curvedDyadicMaximal_le hd hα_gt hγ hq₀1 hq₀2
      refine ⟨r, hr1, Or.inr ⟨hq_gt, hr_gt_q⟩, Real.toNNReal (Real.sqrt (2 * Real.log 2 * B)),
        fun F g hg ↦ ?_⟩
      simpa only [hr_eq] using eLpNorm_sq_curvedDyadicOp_le_of_maximal_gt_two hγ.measurable
        hq₀1 hB F g hg
  obtain ⟨r, hr1, hside, Cv, hvec⟩ := hex_r
  have hr0 : 0 < r := zero_lt_one.trans hr1
  have hr1_enn : (1 : ℝ≥0∞) ≤ ENNReal.ofReal r := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hr1.le
  let θ : ℝ := (q⁻¹ - (2 : ℝ)⁻¹) / (r⁻¹ - (2 : ℝ)⁻¹)
  have hθ_mem : θ ∈ Set.Ioo (0 : ℝ) 1 := by
    rcases hside with ⟨hr_lt_q, hq_lt_2⟩ | ⟨h2_lt_q, hq_lt_r⟩
    · have h1 : (2 : ℝ)⁻¹ < q⁻¹ := inv_strictAnti₀ hq0 hq_lt_2
      have h2 : q⁻¹ < r⁻¹ := inv_strictAnti₀ hr0 hr_lt_q
      refine ⟨div_pos (sub_pos.mpr h1) (sub_pos.mpr (h1.trans h2)), ?_⟩
      dsimp [θ]; rw [div_lt_one (sub_pos.mpr (h1.trans h2))]; linarith
    · have h1 : q⁻¹ < (2 : ℝ)⁻¹ := inv_strictAnti₀ two_pos h2_lt_q
      have h2 : r⁻¹ < q⁻¹ := inv_strictAnti₀ hq0 hq_lt_r
      refine ⟨div_pos_of_neg_of_neg (sub_neg.mpr h1) (sub_neg.mpr (h2.trans h1)), ?_⟩
      dsimp [θ]; rw [div_lt_one_of_neg (sub_neg.mpr (h2.trans h1))]; linarith
  have hq_inv_real : q⁻¹ = (1 - θ) * (2 : ℝ)⁻¹ + θ * r⁻¹ := by
    have hne : r⁻¹ - (2 : ℝ)⁻¹ ≠ 0 := by
      rcases hside with ⟨hr_lt_q, hq_lt_2⟩ | ⟨h2_lt_q, hq_lt_r⟩
      · exact (sub_pos.mpr (inv_strictAnti₀ hr0 (hr_lt_q.trans hq_lt_2))).ne'
      · exact (sub_neg.mpr (inv_strictAnti₀ two_pos (h2_lt_q.trans hq_lt_r))).ne
    have hmul : θ * (r⁻¹ - (2 : ℝ)⁻¹) = q⁻¹ - (2 : ℝ)⁻¹ := div_mul_cancel₀ _ hne
    linarith
  have hq_inv_enn : (ENNReal.ofReal q)⁻¹ =
      ENNReal.ofReal (1 - θ) * (2 : ℝ≥0∞)⁻¹ + ENNReal.ofReal θ * (ENNReal.ofReal r)⁻¹ := by
    rw [← ENNReal.ofReal_inv_of_pos hq0, ← ENNReal.ofReal_inv_of_pos hr0,
      ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_inv_of_pos two_pos,
      ← ENNReal.ofReal_mul (sub_nonneg.mpr hθ_mem.2.le),
      ← ENNReal.ofReal_mul hθ_mem.1.le,
      ← ENNReal.ofReal_add (mul_nonneg (sub_nonneg.mpr hθ_mem.2.le) (by norm_num))
        (mul_nonneg hθ_mem.1.le (inv_nonneg.mpr hr0.le)),
      hq_inv_real]
  obtain ⟨C₀, ε, hε_pos, hL2⟩ := exists_eLpNorm_doubleLP_curvedDyadicOp_two_le hd hα_gt hγ
  obtain ⟨M₁, hLr⟩ := eLpNorm_doubleLP_curvedDyadicOp_Lr hα_pos hγ.measurable hr1 hvec
  choose P_clm hP_clm using fun j : ℤ ↦ exists_clm_anisotropicLP α j
  choose T_clm hT_clm using fun k : ℤ ↦ exists_clm_curvedDyadicOp hγ.measurable k
  let δ : ℝ := (1 - θ) * ε
  have hδ_pos : 0 < δ := mul_pos (sub_pos.mpr hθ_mem.2) hε_pos
  have h1q : 0 < 1 - (2 : ℝ) ^ (-δ) := by
    rw [sub_pos, Real.rpow_neg zero_le_two]
    exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow one_lt_two hδ_pos)
  let Cstep : ℝ≥0 := C₀ ^ (1 - θ) * M₁ ^ θ
  let Ctot : ℝ≥0 := Cstep * Real.toNNReal ((2 / (1 - (2 : ℝ) ^ (-δ))) ^ 2)
  refine ⟨Ctot, fun F f hf2 hfq ↦ ?_⟩
  let Tab : ℤ → ℤ → (E d → ℂ) → E d → ℂ := fun a b h x ↦
    ∑ k ∈ F, anisotropicLP α (k + a) (curvedDyadicOp γ k (anisotropicLP α (k + b) h)) x
  have hTab_meas : ∀ a b {h}, AEStronglyMeasurable h volume →
      AEStronglyMeasurable (Tab a b h) volume :=
    fun a b _ hh ↦ Finset.aestronglyMeasurable_fun_sum F fun k _ ↦
      aestronglyMeasurable_anisotropicLP α (k + a)
        (aestronglyMeasurable_curvedDyadicOp hγ.measurable k
          (aestronglyMeasurable_anisotropicLP α (k + b) hh))
  have hpiece : ∀ a b : ℤ,
      eLpNorm (Tab a b f) (ENNReal.ofReal q) volume ≤
        ENNReal.ofReal ((Cstep : ℝ) * (2 : ℝ) ^ (-δ * (|(a : ℝ)| + |(b : ℝ)|))) *
          eLpNorm f (ENNReal.ofReal q) volume := fun a b ↦ by
    let L : Lp ℂ 2 (volume : Measure (E d)) →L[ℂ] Lp ℂ 2 (volume : Measure (E d)) :=
      ∑ k ∈ F, (P_clm (k + a)).comp ((T_clm k).comp (P_clm (k + b)))
    have hL_ae : ∀ g : Lp ℂ 2 (volume : Measure (E d)), (L g : E d → ℂ) =ᵐ[volume] Tab a b g := by
      intro g
      have hterm : ∀ k ∈ F,
          (((P_clm (k + a)).comp ((T_clm k).comp (P_clm (k + b)))) g : E d → ℂ) =ᵐ[volume]
            anisotropicLP α (k + a) (curvedDyadicOp γ k (anisotropicLP α (k + b) g)) := by
        intro k _
        have hg2 : MemLp (g : E d → ℂ) 2 volume := Lp.memLp g
        have h1 : (P_clm (k + b) g : E d → ℂ) =ᵐ[volume] anisotropicLP α (k + b) g := by
          have h := hP_clm (k + b) g hg2; rwa [Lp.toLp_coeFn g hg2] at h
        have hPb2 : MemLp (P_clm (k + b) g : E d → ℂ) 2 volume := Lp.memLp _
        have h2 : (T_clm k (P_clm (k + b) g) : E d → ℂ) =ᵐ[volume]
            curvedDyadicOp γ k (anisotropicLP α (k + b) g) := by
          have h := hT_clm k (P_clm (k + b) g) hPb2; rw [Lp.toLp_coeFn _ hPb2] at h
          exact h.trans (curvedDyadic_ae_congr hγ.measurable k h1).1
        have hT2 : MemLp (T_clm k (P_clm (k + b) g) : E d → ℂ) 2 volume := Lp.memLp _
        have h3 := hP_clm (k + a) (T_clm k (P_clm (k + b) g)) hT2
        rw [Lp.toLp_coeFn _ hT2] at h3
        exact h3.trans (Eventually.of_forall fun x ↦ anisotropicLP_congr_ae α (k + a) h2 x)
      have hsum : (L g : E d → ℂ) =ᵐ[volume]
          fun x ↦ ∑ k ∈ F,
            (((P_clm (k + a)).comp ((T_clm k).comp (P_clm (k + b)))) g : E d → ℂ) x := by
        simpa only [L, FunLike.coe_sum, Finset.sum_apply] using
          Lp_coeFn_finset_sum F fun k ↦ ((P_clm (k + a)).comp ((T_clm k).comp (P_clm (k + b)))) g
      filter_upwards [hsum, (ae_ball_iff F.countable_toSet).mpr hterm] with x hx1 hx2
      rw [hx1]; exact Finset.sum_congr rfl fun k hk ↦ hx2 k hk
    let d_ab : ℝ≥0 := Real.toNNReal ((2 : ℝ) ^ (-ε * (|(a : ℝ)| + |(b : ℝ)|)))
    let M₀ : ℝ≥0 := C₀ * d_ab
    have hM₀_eq : (M₀ : ℝ≥0∞) =
        ENNReal.ofReal ((C₀ : ℝ) * (2 : ℝ) ^ (-ε * (|(a : ℝ)| + |(b : ℝ)|))) := by
      rw [← ENNReal.ofReal_coe_nnreal, NNReal.coe_mul,
        Real.coe_toNNReal _ (Real.rpow_nonneg zero_le_two _)]
    have h0 : ∀ g : Lp ℂ 2 (volume : Measure (E d)),
        eLpNorm (L g) 2 volume ≤ (M₀ : ℝ≥0∞) * eLpNorm g 2 volume := fun g ↦ by
      rw [eLpNorm_congr_ae (hL_ae g), hM₀_eq]; exact hL2 a b F g (Lp.aestronglyMeasurable g)
    have h1 : ∀ g : Lp ℂ 2 (volume : Measure (E d)), MemLp g (ENNReal.ofReal r) volume →
        eLpNorm (L g) (ENNReal.ofReal r) volume ≤
          (M₁ : ℝ≥0∞) * eLpNorm g (ENNReal.ofReal r) volume :=
      fun g hgr ↦ by rw [eLpNorm_congr_ae (hL_ae g)]; exact hLr a b F g hgr
    have hint := eLpNorm_apply_le_of_L2_and_Lr L hr1_enn ENNReal.ofReal_ne_top hθ_mem hq_inv_enn
      h0 h1 (hf2.toLp f) (hfq.ae_eq hf2.coeFn_toLp.symm)
    have hTab_ae : Tab a b (hf2.toLp f) =ᵐ[volume] Tab a b f := by
      have hterm : ∀ k ∈ F,
          anisotropicLP α (k + a) (curvedDyadicOp γ k (anisotropicLP α (k + b) (hf2.toLp f)))
            =ᵐ[volume]
            anisotropicLP α (k + a) (curvedDyadicOp γ k (anisotropicLP α (k + b) f)) := fun k _ ↦ by
        have h1 : anisotropicLP α (k + b) (hf2.toLp f) =ᵐ[volume] anisotropicLP α (k + b) f :=
          Eventually.of_forall fun x ↦ anisotropicLP_congr_ae α (k + b) hf2.coeFn_toLp x
        have h2 := (curvedDyadic_ae_congr hγ.measurable k h1).1
        exact Eventually.of_forall fun x ↦ anisotropicLP_congr_ae α (k + a) h2 x
      filter_upwards [(ae_ball_iff F.countable_toSet).mpr hterm] with x hx
      exact Finset.sum_congr rfl fun k hk ↦ hx k hk
    rw [eLpNorm_congr_ae ((hL_ae (hf2.toLp f)).trans hTab_ae),
      eLpNorm_congr_ae hf2.coeFn_toLp] at hint
    refine hint.trans_eq ?_
    congr 1; rw [← ENNReal.ofReal_coe_nnreal]; congr 1
    push_cast [M₀, Cstep, d_ab, δ]
    rw [Real.coe_toNNReal _ (Real.rpow_nonneg zero_le_two _),
      Real.mul_rpow (NNReal.coe_nonneg C₀) (Real.rpow_nonneg zero_le_two _),
      ← Real.rpow_mul zero_le_two]
    ring_nf
  let u : ℕ → E d → ℂ := fun N x ↦
    ∑ a ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), ∑ b ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), Tab a b f x
  let v : E d → ℂ := fun x ↦ ∑ k ∈ F, curvedDyadicOp γ k f x
  have hu_meas : ∀ N, AEStronglyMeasurable (u N) volume := fun N ↦
    Finset.aestronglyMeasurable_fun_sum _ fun a _ ↦
      Finset.aestronglyMeasurable_fun_sum _ fun b _ ↦ hTab_meas a b hf2.aestronglyMeasurable
  have hv_meas : AEStronglyMeasurable v volume :=
    Finset.aestronglyMeasurable_fun_sum F fun k _ ↦
      aestronglyMeasurable_curvedDyadicOp hγ.measurable k hf2.aestronglyMeasurable
  have hu_bd : ∀ N, eLpNorm (u N) (ENNReal.ofReal q) volume ≤
      (Ctot : ℝ≥0∞) * eLpNorm f (ENNReal.ofReal q) volume := fun N ↦ by
    let I := Finset.Icc (-(N : ℤ)) (N : ℤ)
    have hsum_le : eLpNorm (u N) (ENNReal.ofReal q) volume ≤
        ∑ a ∈ I, ∑ b ∈ I, eLpNorm (Tab a b f) (ENNReal.ofReal q) volume := by
      have hu_eq : u N = ∑ a ∈ I, fun x ↦ ∑ b ∈ I, Tab a b f x := by ext x; simp [u, I]
      rw [hu_eq]
      refine (eLpNorm_sum_le hq1_enn).trans (Finset.sum_le_sum fun a _ ↦ ?_)
      have ha_eq : (fun x ↦ ∑ b ∈ I, Tab a b f x) = ∑ b ∈ I, Tab a b f := by ext x; simp
      rw [ha_eq]; exact eLpNorm_sum_le hq1_enn
    calc eLpNorm (u N) (ENNReal.ofReal q) volume
        ≤ ∑ a ∈ I, ∑ b ∈ I,
            ENNReal.ofReal ((Cstep : ℝ) * (2 : ℝ) ^ (-δ * (|(a : ℝ)| + |(b : ℝ)|))) *
              eLpNorm f (ENNReal.ofReal q) volume :=
          hsum_le.trans (Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ hpiece a b)
      _ = (∑ a ∈ I, ∑ b ∈ I,
            ENNReal.ofReal ((Cstep : ℝ) * (2 : ℝ) ^ (-δ * (|(a : ℝ)| + |(b : ℝ)|)))) *
            eLpNorm f (ENNReal.ofReal q) volume := by
          simp_rw [← Finset.sum_mul]
      _ ≤ (Ctot : ℝ≥0∞) * eLpNorm f (ENNReal.ofReal q) volume := by
          refine mul_le_mul_of_nonneg_right ?_ zero_le
          have hreal_sum : ∑ a ∈ I, ∑ b ∈ I,
              (Cstep : ℝ) * (2 : ℝ) ^ (-δ * (|(a : ℝ)| + |(b : ℝ)|)) ≤
                (Cstep : ℝ) * (2 / (1 - (2 : ℝ) ^ (-δ))) ^ 2 := by
            have hfac : ∑ a ∈ I, ∑ b ∈ I,
                (Cstep : ℝ) * (2 : ℝ) ^ (-δ * (|(a : ℝ)| + |(b : ℝ)|)) =
                (Cstep : ℝ) * ((∑ a ∈ I, (2 : ℝ) ^ (-δ * |(a : ℝ)|)) *
                  (∑ b ∈ I, (2 : ℝ) ^ (-δ * |(b : ℝ)|))) := by
              rw [Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun a _ ↦ ?_
              rw [Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun b _ ↦ ?_
              rw [mul_add, Real.rpow_add two_pos]
            rw [hfac, sq]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul (sum_two_rpow_neg_abs_le hδ_pos I) (sum_two_rpow_neg_abs_le hδ_pos I)
                (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity))
              (NNReal.coe_nonneg _)
          have hofReal_eq : ∑ a ∈ I, ∑ b ∈ I,
                ENNReal.ofReal ((Cstep : ℝ) * (2 : ℝ) ^ (-δ * (|(a : ℝ)| + |(b : ℝ)|))) =
              ENNReal.ofReal (∑ a ∈ I, ∑ b ∈ I,
                (Cstep : ℝ) * (2 : ℝ) ^ (-δ * (|(a : ℝ)| + |(b : ℝ)|))) := by
            rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity]
            exact Finset.sum_congr rfl fun a _ ↦
              (ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity).symm
          rw [hofReal_eq, ← ENNReal.ofReal_coe_nnreal]
          refine ENNReal.ofReal_le_ofReal ?_
          calc ∑ a ∈ I, ∑ b ∈ I, (Cstep : ℝ) * (2 : ℝ) ^ (-δ * (|(a : ℝ)| + |(b : ℝ)|))
              ≤ (Cstep : ℝ) * (2 / (1 - (2 : ℝ) ^ (-δ))) ^ 2 := hreal_sum
            _ = (Ctot : ℝ) := by
                dsimp only [Ctot]
                conv_rhs => rw [NNReal.coe_mul, Real.coe_toNNReal _ (sq_nonneg _)]
  have hu_L2 : Tendsto (fun N : ℕ ↦ eLpNorm (u N - v) 2 volume) atTop (𝓝 0) := by
    refine (tendsto_L2_sum_doubleLP_curvedDyadicOp hd hα_pos hγ.measurable hf2 F).congr fun N ↦ ?_
    have hneg : u N - v = -(fun x ↦ v x - u N x) := by ext x; simp [Pi.sub_apply, Pi.neg_apply]
    rw [hneg, eLpNorm_neg]
  obtain ⟨ns, _, hns_ae⟩ :=
    (tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero hu_L2).exists_seq_tendsto_ae
  exact eLpNorm_le_of_ae_tendsto hq0 (fun i ↦ hu_meas (ns i)) hv_meas hns_ae fun i ↦ hu_bd (ns i)

/-- **Uniform $L^q$ bound for finite dyadic curved Hilbert sums ($1 < q < \infty$)** along a
homogeneous power curve $\gamma$ with exponents $\alpha_i > 1$. -/
theorem exists_eLpNorm_sum_curvedDyadicOp_le {d : ℕ} (hd : 0 < d) {α : Fin d → ℝ}
    (hα_gt : ∀ i, 1 < α i) {γ : ℝ → EuclideanSpace ℝ (Fin d)} (hγ : IsHomogeneousCurve α γ)
    {q : ℝ} (hq : 1 < q) :
    ∃ C : ℝ≥0, ∀ (F : Finset ℤ) (f : EuclideanSpace ℝ (Fin d) → ℂ),
      MemLp f 2 volume → MemLp f (ENNReal.ofReal q) volume →
      eLpNorm (fun x ↦ ∑ k ∈ F, curvedDyadicOp γ k f x) (ENNReal.ofReal q) volume ≤
        (C : ℝ≥0∞) * eLpNorm f (ENNReal.ofReal q) volume := by
  rcases eq_or_ne q 2 with rfl | hq2
  · obtain ⟨C, hC⟩ := exists_eLpNorm_sum_curvedDyadicOp_two_le hd hα_gt hγ
    exact ⟨C, fun F f hf2 _ ↦ by
      simpa only [ENNReal.ofReal_ofNat] using hC F f hf2.aestronglyMeasurable⟩
  · exact exists_eLpNorm_sum_curvedDyadicOp_le_of_ne_two hd hα_gt hγ hq hq2

end SingularIntegral

end PaperLib.MeasureTheory
