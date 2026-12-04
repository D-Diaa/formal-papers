module

public import PaperLib.Analysis.HarmonicAnalysis.CurvedHilbert.Basic

import PaperLib.Analysis.HarmonicAnalysis.CurvedHilbert.Bootstrap
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Extend

/-!
# Stein–Wainger $L^q$ Boundedness for Curved Hilbert Transforms

This module proves under standard Lean axioms the Stein–Wainger $L^q(\mathbb{R}^d)$ boundedness
theorem ($1 < q < \infty$) for principal-value Hilbert transforms along homogeneous power curves
(Nagel–Rivière–Wainger 1976; Stein–Wainger 1978, Theorems 1 and D; Duoandikoetxea–Rubio de Francia
1986; Stein 1993, Ch. XI, §2.4, Theorem 1), establishes Borel measurability of truncated and
principal-value curved Hilbert transforms, lifts the uniform $L^q$ bound via Fubini's theorem and
Haar measure uniqueness to arbitrary product spaces and invertible continuous linear equivalences on
finite-dimensional real normed spaces, and constructs the unique continuous linear extension
`MeasureTheory.curvedHilbertCLM` on $L^p(\mathbb{R}^d)$ ($1 < p < \infty$).

## Main declarations

* **Measurability**: `MeasureTheory.measurable_curvedHilbertTruncated`,
  `MeasureTheory.measurable_curvedHilbertTransform_of_hasCurvedHilbertPV`.
* **Stein–Wainger theorem**: `MeasureTheory.stein_wainger_homogeneous_curvedHilbert_lp`.
* **Product and linear-equivalence lifting**:
  `MeasureTheory.hasCurvedHilbertPV_product_schwartz`,
  `MeasureTheory.curvedHilbert_product_eLpNorm_le`,
  `MeasureTheory.curvedHilbert_subspace_equiv_eLpNorm_le`,
  `MeasureTheory.curvedHilbert_euclidean_subspace_equiv_eLpNorm_le`.
* **Continuous linear extension on $L^p(\mathbb{R}^d)$**:
  `MeasureTheory.curvedHilbertCLM`, `MeasureTheory.curvedHilbertCLM_toLp_ae_eq`,
  `MeasureTheory.curvedHilbertCLM_unique`, `MeasureTheory.norm_curvedHilbertCLM_le`.
-/

public section

open Filter Metric PaperLib.MeasureTheory Set Topology
open scoped BigOperators ENNReal NNReal SchwartzMap

namespace MeasureTheory

/-! ### 1. Borel Measurability Under Standard Lean Axioms -/

section Measurability

variable {E : Type*} [NormedAddCommGroup E] [SecondCountableTopology E]
  [MeasurableSpace E] [BorelSpace E]

/-- Under standard Lean axioms, for any Borel measurable curve `γ : ℝ → E` and Borel measurable
function `f : E → ℂ` on a second-countable normed group `E`, every `ε`-truncated curved Hilbert
transform `curvedHilbertTruncated γ f ε` is Borel measurable. -/
theorem measurable_curvedHilbertTruncated {γ : ℝ → E} (hγ : Measurable γ) {f : E → ℂ}
    (hf : Measurable f) (ε : ℝ) : Measurable (curvedHilbertTruncated γ f ε) := by
  have hjoint : StronglyMeasurable (Function.uncurry fun (x : E) (t : ℝ) ↦
      f (x - γ t) / (t : ℂ)) :=
    ((hf.comp (measurable_fst.sub (hγ.comp measurable_snd))).div
      (Complex.measurable_ofReal.comp measurable_snd)).stronglyMeasurable
  simpa only [curvedHilbertTruncated_def] using
    (hjoint.integral_prod_right (ν := volume.restrict {t : ℝ | ε < |t|})).measurable

/-- Under standard Lean axioms, if `γ : ℝ → E` and `f : E → ℂ` are Borel measurable and the
pointwise principal value exists everywhere on `E`, then `curvedHilbertTransform γ f` is Borel
measurable as the sequential limit along `ε_n = (n + 1)⁻¹`. -/
theorem measurable_curvedHilbertTransform_of_hasCurvedHilbertPV {γ : ℝ → E} (hγ : Measurable γ)
    {f : E → ℂ} (hf : Measurable f)
    (hpv : ∀ x : E, HasCurvedHilbertPV γ f x (curvedHilbertTransform γ f x)) :
    Measurable (curvedHilbertTransform γ f) := by
  have hinv_gt : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      (Filter.Eventually.of_forall fun n : ℕ ↦ show (0 : ℝ) < ((n : ℝ) + 1)⁻¹ by positivity)
  exact measurable_of_tendsto_metrizable
    (fun n ↦ measurable_curvedHilbertTruncated hγ hf ((n : ℝ) + 1)⁻¹)
    (tendsto_pi_nhds.mpr fun x ↦ ((hasCurvedHilbertPV_iff _ _ _ _).mp (hpv x)).comp hinv_gt)

end Measurability

/-! ### 2. Stein–Wainger $L^q$ Boundedness Theorem -/

private lemma eLpNorm_le_of_ae_tendsto_sw {α F : Type*} [MeasurableSpace α] {μ : Measure α}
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

/-- **Stein–Wainger theorem for homogeneous curved Hilbert transforms**
(A. Nagel, N. M. Rivière, and S. Wainger, *"On Hilbert transforms along curves. II"*, *Amer. J.
Math.* **98** (1976), 395–403; E. M. Stein and S. Wainger, *"Problems in harmonic analysis related
to curvature"*, *Bull. Amer. Math. Soc.* **84** (1978), 1239–1295, Theorem 1 and Theorem D,
p. 1244; J. Duoandikoetxea and J. L. Rubio de Francia, *"Maximal and singular integral operators
via Fourier transform estimates"*, *Invent. Math.* **84** (1986), 541–561; E. M. Stein,
*Harmonic Analysis: Real-Variable Methods, Orthogonality, and Oscillatory Integrals*, Princeton
Mathematical Series **43**, Princeton University Press, 1993, Ch. XI, §2.4, Theorem 1): for any
homogeneous power curve $\gamma : \mathbb{R} \to \mathbb{R}^d$ ($d \ge 1$) with strictly increasing
positive exponents $0 < \alpha_0 < \dots < \alpha_{d-1}$ and admissible power components, the
principal-value Hilbert transform along $\gamma$ is bounded on $L^q(\mathbb{R}^d)$ for every
$1 < q < \infty$. -/
theorem stein_wainger_homogeneous_curvedHilbert_lp
    {d : ℕ} (hd : 0 < d) {α : Fin d → ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin d)}
    (hγ : IsHomogeneousCurve α γ) {q : ℝ} (hq : 1 < q) :
    ∃ C : ℝ≥0, ∀ f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ),
      MemLp (curvedHilbertTransform γ f) (ENNReal.ofReal q) volume ∧
        eLpNorm (curvedHilbertTransform γ f) (ENNReal.ofReal q) volume ≤
          (C : ℝ≥0∞) * eLpNorm ⇑f (ENNReal.ofReal q) volume := by
  have hα_pos : ∀ i, 0 < α i := ((isHomogeneousCurve_iff α γ).mp hγ).1
  have hα_mono : StrictMono α := ((isHomogeneousCurve_iff α γ).mp hγ).2.1
  let i₀ : Fin d := ⟨0, hd⟩
  let r : ℝ := 2 / α i₀
  have hr : 0 < r := div_pos two_pos (hα_pos i₀)
  have hα'_gt : ∀ i : Fin d, 1 < r * α i := fun i ↦ by
    have hle : α i₀ ≤ α i := hα_mono.monotone (Nat.zero_le i.val)
    have hge : 2 ≤ r * α i := by
      calc (2 : ℝ) = r * α i₀ := by dsimp [r]; field_simp [(hα_pos i₀).ne']
        _ ≤ r * α i := mul_le_mul_of_nonneg_left hle hr.le
    linarith
  let γ' : ℝ → EuclideanSpace ℝ (Fin d) := fun s ↦ γ (oddRpow r s)
  have hγ' : IsHomogeneousCurve (fun i ↦ r * α i) γ' := isHomogeneousCurve_comp_oddRpow hγ hr
  obtain ⟨C', hC'⟩ := exists_eLpNorm_sum_curvedDyadicOp_le hd hα'_gt hγ' hq
  refine ⟨Real.toNNReal r * C', fun f ↦ ?_⟩
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hf2 : MemLp (f : EuclideanSpace ℝ (Fin d) → ℂ) 2 volume := f.memLp 2 volume
  have hfq : MemLp (f : EuclideanSpace ℝ (Fin d) → ℂ) (ENNReal.ofReal q) volume :=
    f.memLp (ENNReal.ofReal q) volume
  let u : ℕ → EuclideanSpace ℝ (Fin d) → ℂ := fun N x ↦
    ∑ k ∈ Finset.Ico (-(N : ℤ)) (N : ℤ), curvedDyadicOp γ' k f x
  have hu_meas : ∀ N, AEStronglyMeasurable (u N) volume := fun N ↦
    Finset.aestronglyMeasurable_fun_sum _ fun k _ ↦
      aestronglyMeasurable_curvedDyadicOp hγ'.measurable k hf2.aestronglyMeasurable
  have hu_lim : ∀ x : EuclideanSpace ℝ (Fin d),
      Tendsto (fun N ↦ u N x) atTop (𝓝 (curvedHilbertTransform γ' f x)) :=
    fun x ↦ tendsto_sum_curvedDyadicOp_schwartz hd hγ' f x
  have hH'_meas : AEStronglyMeasurable (curvedHilbertTransform γ' f) volume :=
    aestronglyMeasurable_of_tendsto_ae atTop hu_meas (Eventually.of_forall hu_lim)
  have hH'_bd : eLpNorm (curvedHilbertTransform γ' f) (ENNReal.ofReal q) volume ≤
      (C' : ℝ≥0∞) * eLpNorm ⇑f (ENNReal.ofReal q) volume :=
    eLpNorm_le_of_ae_tendsto_sw hq0 hu_meas hH'_meas (Eventually.of_forall hu_lim)
      fun N ↦ hC' (Finset.Ico (-(N : ℤ)) (N : ℤ)) f hf2 hfq
  have hreparam : curvedHilbertTransform γ f = (r : ℂ) • curvedHilbertTransform γ' f := by
    ext x; exact curvedHilbertTransform_reparam_oddRpow hd hγ hr f x
  have hr_enorm : ‖(r : ℂ)‖ₑ = ENNReal.ofReal r := by
    change (‖(r : ℂ)‖₊ : ℝ≥0∞) = ENNReal.ofReal r
    rw [Complex.nnNorm_real, ← Real.eNorm_eq_ofReal hr.le]; rfl
  have hH_bd : eLpNorm (curvedHilbertTransform γ f) (ENNReal.ofReal q) volume ≤
      ((Real.toNNReal r * C' : ℝ≥0) : ℝ≥0∞) * eLpNorm ⇑f (ENNReal.ofReal q) volume := by
    rw [hreparam, eLpNorm_const_smul, hr_enorm, ENNReal.coe_mul,
      ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ hr.le, mul_assoc]
    exact mul_le_mul_of_nonneg_left hH'_bd zero_le
  exact ⟨hH_bd.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hfq.eLpNorm_lt_top), hH_bd⟩

/-! ### 3. Product-Space and Continuous-Linear-Equivalence Lifting -/

section ProductAndSubspaceLift

private noncomputable def prodSliceSchwartz {d : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : 𝓢(EuclideanSpace ℝ (Fin d) × F, ℂ)) (y : F) : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
  have htemp : Function.HasTemperateGrowth (fun x : EuclideanSpace ℝ (Fin d) ↦ (x, y)) := by
    have hfun : (fun x : EuclideanSpace ℝ (Fin d) ↦ (x, y)) =
        fun x ↦ ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin d)) F x + (0, y) :=
      funext fun x ↦ by simp
    rw [hfun]
    exact (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin d)) F).hasTemperateGrowth.add
      (Function.HasTemperateGrowth.const (0, y))
  have hanti : AntilipschitzWith 1 (fun x : EuclideanSpace ℝ (Fin d) ↦ (x, y)) :=
    (Isometry.of_dist_eq fun x₁ x₂ ↦ by simp [Prod.dist_eq]).antilipschitzWith
  SchwartzMap.compCLMOfAntilipschitz ℂ htemp hanti f

private lemma prodSliceSchwartz_apply {d : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : 𝓢(EuclideanSpace ℝ (Fin d) × F, ℂ)) (y : F) (x : EuclideanSpace ℝ (Fin d)) :
    prodSliceSchwartz f y x = f (x, y) := rfl

private lemma curvedHilbertTruncated_prod_eq_slice {d : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (γ : ℝ → EuclideanSpace ℝ (Fin d)) (f : 𝓢(EuclideanSpace ℝ (Fin d) × F, ℂ))
    (ε : ℝ) (x : EuclideanSpace ℝ (Fin d)) (y : F) :
    curvedHilbertTruncated (fun t ↦ (γ t, (0 : F))) f ε (x, y) =
      curvedHilbertTruncated γ (prodSliceSchwartz f y) ε x := by
  simp only [curvedHilbertTruncated_apply, Prod.mk_sub_mk, sub_zero, prodSliceSchwartz_apply]

private lemma curvedHilbertTransform_prod_eq_slice {d : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (γ : ℝ → EuclideanSpace ℝ (Fin d)) (f : 𝓢(EuclideanSpace ℝ (Fin d) × F, ℂ))
    (x : EuclideanSpace ℝ (Fin d)) (y : F) :
    curvedHilbertTransform (fun t ↦ (γ t, (0 : F))) f (x, y) =
      curvedHilbertTransform γ (prodSliceSchwartz f y) x := by
  simp only [curvedHilbertTransform_apply, curvedHilbertTruncated_prod_eq_slice]

/-- Under standard Lean axioms, for `0 < d`, any homogeneous curve `γ` on `ℝ^d`, any normed space
`F`, and any Schwartz function `f ∈ 𝓢(ℝ^d × F, ℂ)`, the principal-value curved Hilbert transform
along `t ↦ (γ t, 0)` exists at every point `z ∈ ℝ^d × F`. -/
theorem hasCurvedHilbertPV_product_schwartz {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {d : ℕ} (hd : 0 < d) {α : Fin d → ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin d)}
    (hγ : IsHomogeneousCurve α γ) (f : 𝓢(EuclideanSpace ℝ (Fin d) × F, ℂ))
    (z : EuclideanSpace ℝ (Fin d) × F) :
    HasCurvedHilbertPV (fun t ↦ (γ t, (0 : F))) f z
      (curvedHilbertTransform (fun t ↦ (γ t, (0 : F))) f z) := by
  rcases z with ⟨x, y⟩
  rw [hasCurvedHilbertPV_iff, curvedHilbertTransform_prod_eq_slice]
  simp_rw [curvedHilbertTruncated_prod_eq_slice]
  exact (hasCurvedHilbertPV_iff _ _ _ _).mp
    (hasCurvedHilbertPV_curvedHilbertTransform_schwartz hd hγ (prodSliceSchwartz f y) x)

/-- **Product-space Fubini lifting of Stein–Wainger**: for `0 < d`, any homogeneous curve `γ` on
`ℝ^d`, and `1 < q`, there exists `C : ℝ≥0` (depending only on `d`, `α`, `γ`, `q`) such that for
every second-countable Borel real normed space `F`, every σ-finite (or `SFinite`) measure `ν` on
`F`, and every `f ∈ 𝓢(ℝ^d × F, ℂ)`, the curved Hilbert transform along `t ↦ (γ t, 0)` satisfies
`eLpNorm (H_{(γ, 0)} f) q (volume.prod ν) ≤ C * eLpNorm f q (volume.prod ν)`. -/
theorem curvedHilbert_product_eLpNorm_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [SecondCountableTopology F] [MeasurableSpace F] [BorelSpace F]
    {d : ℕ} (hd : 0 < d) {α : Fin d → ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin d)}
    (hγ : IsHomogeneousCurve α γ) {q : ℝ} (hq : 1 < q) :
    ∃ C : ℝ≥0, ∀ (ν : Measure F) [SFinite ν] (f : 𝓢(EuclideanSpace ℝ (Fin d) × F, ℂ)),
      eLpNorm (curvedHilbertTransform (fun t ↦ (γ t, (0 : F))) f) (ENNReal.ofReal q)
        (volume.prod ν) ≤
        (C : ℝ≥0∞) * eLpNorm (f : EuclideanSpace ℝ (Fin d) × F → ℂ) (ENNReal.ofReal q)
          (volume.prod ν) := by
  obtain ⟨C, hC⟩ := stein_wainger_homogeneous_curvedHilbert_lp hd hγ hq
  refine ⟨C, fun ν _ f ↦ ?_⟩
  have hq_pos : 0 < q := zero_lt_one.trans hq
  let qnn : ℝ≥0 := ⟨q, hq_pos.le⟩
  have hqnn_ne : qnn ≠ 0 := NNReal.coe_ne_zero.mp hq_pos.ne'
  have hqnn_coe : (qnn : ℝ≥0∞) = ENNReal.ofReal q := (ENNReal.ofReal_eq_coe_nnreal hq_pos.le).symm
  let γP : ℝ → EuclideanSpace ℝ (Fin d) × F := fun t ↦ (γ t, 0)
  have hγP_meas : Measurable γP := hγ.measurable.prodMk measurable_const
  have hH_meas : Measurable (curvedHilbertTransform γP f) :=
    measurable_curvedHilbertTransform_of_hasCurvedHilbertPV hγP_meas f.continuous.measurable
      (hasCurvedHilbertPV_product_schwartz hd hγ f)
  have hf_meas : Measurable (f : EuclideanSpace ℝ (Fin d) × F → ℂ) := f.continuous.measurable
  have hpow_eq : ∀ {g : EuclideanSpace ℝ (Fin d) × F → ℂ}, Measurable g →
      eLpNorm g (ENNReal.ofReal q) (volume.prod ν) ^ q =
        ∫⁻ y : F, eLpNorm (fun x ↦ g (x, y)) (ENNReal.ofReal q) volume ^ q ∂ν :=
    fun {g} hg ↦ by
      rw [← hqnn_coe]
      change eLpNorm g (qnn : ℝ≥0∞) (volume.prod ν) ^ (qnn : ℝ) =
        ∫⁻ y : F, eLpNorm (fun x ↦ g (x, y)) (qnn : ℝ≥0∞) volume ^ (qnn : ℝ) ∂ν
      rw [eLpNorm_nnreal_pow_eq_lintegral hqnn_ne hg.aestronglyMeasurable,
        lintegral_prod_symm _ (hg.eNorm.pow_const (qnn : ℝ)).aemeasurable]
      refine lintegral_congr fun y ↦ ?_
      have hgy : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦ g (x, y)) :=
        hg.comp (measurable_id.prodMk measurable_const)
      exact (eLpNorm_nnreal_pow_eq_lintegral hqnn_ne hgy.aestronglyMeasurable).symm
  have hf_slice_meas : Measurable (fun y : F ↦
      eLpNorm (fun x ↦ (f (x, y) : ℂ)) (ENNReal.ofReal q) volume ^ q) := by
    have hfun : (fun y : F ↦ eLpNorm (fun x ↦ (f (x, y) : ℂ)) (ENNReal.ofReal q) volume ^ q) =
        fun y ↦ ∫⁻ x : EuclideanSpace ℝ (Fin d), ‖f (x, y)‖ₑ ^ q ∂volume :=
      funext fun y ↦ by
        have hfy : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦ (f (x, y) : ℂ)) :=
          hf_meas.comp (measurable_id.prodMk measurable_const)
        rw [← hqnn_coe]
        exact eLpNorm_nnreal_pow_eq_lintegral hqnn_ne hfy.aestronglyMeasurable
    rw [hfun]
    have h1 : Measurable (fun p : F × EuclideanSpace ℝ (Fin d) ↦ ‖f (p.2, p.1)‖ₑ ^ q) :=
      (hf_meas.comp (measurable_snd.prodMk measurable_fst)).eNorm.pow_const q
    exact h1.lintegral_prod_right'
  have hpow_le : eLpNorm (curvedHilbertTransform γP f) (ENNReal.ofReal q) (volume.prod ν) ^ q ≤
      ((C : ℝ≥0∞) * eLpNorm (f : EuclideanSpace ℝ (Fin d) × F → ℂ) (ENNReal.ofReal q)
        (volume.prod ν)) ^ q := by
    rw [hpow_eq hH_meas, ENNReal.mul_rpow_of_nonneg _ _ hq_pos.le, hpow_eq hf_meas,
      ← lintegral_const_mul ((C : ℝ≥0∞) ^ q) hf_slice_meas]
    refine lintegral_mono fun y ↦ ?_
    have hslice : (fun x ↦ curvedHilbertTransform γP f (x, y)) =
        curvedHilbertTransform γ (prodSliceSchwartz f y) :=
      funext fun x ↦ curvedHilbertTransform_prod_eq_slice γ f x y
    rw [hslice, ← ENNReal.mul_rpow_of_nonneg _ _ hq_pos.le]
    exact ENNReal.rpow_le_rpow (hC (prodSliceSchwartz f y)).2 hq_pos.le
  have hrpow_inv := ENNReal.rpow_le_rpow hpow_le (inv_nonneg.mpr hq_pos.le)
  rwa [← ENNReal.rpow_mul, ← ENNReal.rpow_mul, mul_inv_cancel₀ hq_pos.ne', ENNReal.rpow_one,
    ENNReal.rpow_one] at hrpow_inv

/-- **Uniform subspace and continuous-linear-equivalence lifting of Stein–Wainger**:
for finite-dimensional Borel real normed spaces `E` and `F` with an additive Haar measure `μ` on
`E`, `0 < d`, any homogeneous power curve `γ` on `ℝ^d`, and `1 < q`, there exists a constant
`C : ℝ≥0` **independent of `e`, `μ`, and `f`** such that for every continuous linear equivalence
`e : E ≃L[ℝ] EuclideanSpace ℝ (Fin d) × F` and every Schwartz function `f ∈ 𝓢(E, ℂ)`, along the
embedded curve `γ_E(t) = e.symm (γ t, 0)` the principal value exists everywhere on `E`, belongs to
`L^q(μ)`, and satisfies `eLpNorm (H_{γ_E} f) q μ ≤ C * eLpNorm f q μ`. -/
theorem curvedHilbert_subspace_equiv_eLpNorm_le
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    (μ : Measure E := by volume_tac) [μ.IsAddHaarMeasure]
    {d : ℕ} (hd : 0 < d) {α : Fin d → ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin d)}
    (hγ : IsHomogeneousCurve α γ) {q : ℝ} (hq : 1 < q) :
    ∃ C : ℝ≥0, ∀ (e : E ≃L[ℝ] EuclideanSpace ℝ (Fin d) × F) (f : 𝓢(E, ℂ)),
      let γE : ℝ → E := fun t ↦ e.symm (γ t, 0)
      (∀ x : E, HasCurvedHilbertPV γE f x (curvedHilbertTransform γE f x)) ∧
        MemLp (curvedHilbertTransform γE f) (ENNReal.ofReal q) μ ∧
        eLpNorm (curvedHilbertTransform γE f) (ENNReal.ofReal q) μ ≤
          (C : ℝ≥0∞) * eLpNorm (f : E → ℂ) (ENNReal.ofReal q) μ := by
  obtain ⟨C, hC⟩ := curvedHilbert_product_eLpNorm_le (F := F) hd hγ hq
  refine ⟨C, fun e f ↦ ?_⟩
  intro γE
  let p : ℝ≥0∞ := ENNReal.ofReal q
  have hp_pos : 0 < p := ENNReal.ofReal_pos.mpr (zero_lt_one.trans hq)
  have hp_ne_zero : p ≠ 0 := hp_pos.ne'
  have hp_ne_top : p ≠ ∞ := ENNReal.ofReal_ne_top
  let γP : ℝ → EuclideanSpace ℝ (Fin d) × F := fun t ↦ (γ t, 0)
  let g : 𝓢(EuclideanSpace ℝ (Fin d) × F, ℂ) :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e.symm f
  have hg_coe : (g : EuclideanSpace ℝ (Fin d) × F → ℂ) = f ∘ e.symm := rfl
  have hH_eq : ∀ x : E, curvedHilbertTransform γE f x = curvedHilbertTransform γP g (e x) :=
    fun x ↦ by
      change curvedHilbertTransform (e.symm ∘ γP) f x = _
      conv_lhs => rw [← e.symm_apply_apply x]
      exact curvedHilbertTransform_comp_continuousLinearEquiv e.symm γP f (e x)
  have hpv : ∀ x : E, HasCurvedHilbertPV γE f x (curvedHilbertTransform γE f x) := fun x ↦ by
    rw [hH_eq x]
    change HasCurvedHilbertPV (e.symm ∘ γP) f x _
    conv_lhs => rw [show x = e.symm (e x) from (e.symm_apply_apply x).symm]
    rw [hasCurvedHilbertPV_comp_continuousLinearEquiv_iff e.symm γP f (e x)]
    exact hasCurvedHilbertPV_product_schwartz hd hγ g (e x)
  let ν : Measure F := Measure.addHaar
  let ρ : Measure (EuclideanSpace ℝ (Fin d) × F) := volume.prod ν
  have hmap_smul : μ.map e = (Measure.addHaarScalarFactor (μ.map e) ρ : ℝ≥0∞) • ρ :=
    Measure.isAddLeftInvariant_eq_smul (μ.map e) ρ
  let c : ℝ≥0∞ := Measure.addHaarScalarFactor (μ.map e) ρ
  have hemb : MeasurableEmbedding (e : E → EuclideanSpace ℝ (Fin d) × F) :=
    e.toHomeomorph.measurableEmbedding
  have heLp_comp : ∀ h : EuclideanSpace ℝ (Fin d) × F → ℂ,
      eLpNorm (h ∘ e) p μ = c ^ (1 / p).toReal * eLpNorm h p ρ := fun h ↦ by
    rw [← hemb.eLpNorm_map_measure, hmap_smul,
      eLpNorm_smul_measure_of_ne_zero_of_ne_top hp_ne_zero hp_ne_top, smul_eq_mul]
  have hH_comp : curvedHilbertTransform γE f = curvedHilbertTransform γP g ∘ e := funext hH_eq
  have hf_comp : (f : E → ℂ) = (g : EuclideanSpace ℝ (Fin d) × F → ℂ) ∘ e :=
    funext fun x ↦ by simp [hg_coe]
  have hbound : eLpNorm (curvedHilbertTransform γE f) p μ ≤
      (C : ℝ≥0∞) * eLpNorm (f : E → ℂ) p μ := by
    rw [hH_comp, heLp_comp, hf_comp, heLp_comp, ← mul_left_comm]
    exact mul_le_mul' le_rfl (hC ν g)
  have hf_mem : MemLp (f : E → ℂ) p μ := f.memLp p μ
  exact ⟨hpv, lt_of_le_of_lt hbound (ENNReal.mul_lt_top ENNReal.coe_lt_top hf_mem), hbound⟩

private noncomputable def euclideanSplitEquiv {d N : ℕ} (hdN : d ≤ N) :
    EuclideanSpace ℝ (Fin N) ≃L[ℝ] EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin (N - d)) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun x :=
        (WithLp.toLp 2 fun i : Fin d ↦ x ⟨i, lt_of_lt_of_le i.isLt hdN⟩,
         WithLp.toLp 2 fun k : Fin (N - d) ↦ x ⟨d + k, by omega⟩)
      map_add' x y := by ext i <;> rfl
      map_smul' r x := by ext i <;> rfl
      invFun p := WithLp.toLp 2 fun j : Fin N ↦
        if h : (j : ℕ) < d then p.1 ⟨j, h⟩ else p.2 ⟨(j : ℕ) - d, by omega⟩
      left_inv x := by
        ext j; dsimp only
        split_ifs with h
        · rfl
        · refine congrArg (fun idx : Fin N ↦ x.ofLp idx) ?_
          apply Fin.ext; dsimp only; omega
      right_inv p := by
        rcases p with ⟨u, v⟩; ext i
        · simp only [i.isLt, ↓reduceDIte]
        · have hnot : ¬ (d + (i : ℕ)) < d := by omega
          simp only [hnot, ↓reduceDIte]
          refine congrArg (fun idx : Fin (N - d) ↦ v.ofLp idx) ?_
          apply Fin.ext; dsimp only; omega }

/-- **Euclidean subspace and linear-automorphism specialization**: for `0 < d`, `d ≤ N`, any
homogeneous curve `γ` on `ℝ^d`, and `1 < q`, there exists `C : ℝ≥0` independent of `N`, `A`, and
`f` such that for every `A : ℝ^N ≃L[ℝ] ℝ^N` and `f ∈ 𝓢(ℝ^N, ℂ)`, the curved Hilbert transform
along `t ↦ A (γ(t), 0)` satisfies pointwise PV convergence, `MemLp`, and the uniform `L^q(ℝ^N)`
bound with constant `C`. -/
theorem curvedHilbert_euclidean_subspace_equiv_eLpNorm_le
    {d N : ℕ} (hd : 0 < d) (hdN : d ≤ N) {α : Fin d → ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin d)}
    (hγ : IsHomogeneousCurve α γ) {q : ℝ} (hq : 1 < q) :
    ∃ C : ℝ≥0, ∀ (A : EuclideanSpace ℝ (Fin N) ≃L[ℝ] EuclideanSpace ℝ (Fin N))
      (f : 𝓢(EuclideanSpace ℝ (Fin N), ℂ)),
      let γN : ℝ → EuclideanSpace ℝ (Fin N) := fun t ↦
        A (WithLp.toLp 2 fun j : Fin N ↦ if h : (j : ℕ) < d then γ t ⟨j, h⟩ else 0)
      (∀ x : EuclideanSpace ℝ (Fin N),
          HasCurvedHilbertPV γN f x (curvedHilbertTransform γN f x)) ∧
        MemLp (curvedHilbertTransform γN f) (ENNReal.ofReal q) volume ∧
        eLpNorm (curvedHilbertTransform γN f) (ENNReal.ofReal q) volume ≤
          (C : ℝ≥0∞) * eLpNorm (f : EuclideanSpace ℝ (Fin N) → ℂ) (ENNReal.ofReal q) volume := by
  obtain ⟨C, hC⟩ := curvedHilbert_subspace_equiv_eLpNorm_le
    (E := EuclideanSpace ℝ (Fin N)) (F := EuclideanSpace ℝ (Fin (N - d))) volume hd hγ hq
  refine ⟨C, fun A f ↦ ?_⟩
  let e := A.symm.trans (euclideanSplitEquiv hdN)
  have hγ_eq : (fun t ↦ e.symm (γ t, 0)) = fun t ↦
      A (WithLp.toLp 2 fun j : Fin N ↦ if h : (j : ℕ) < d then γ t ⟨j, h⟩ else 0) := by
    ext t j; rfl
  simpa only [hγ_eq] using hC e f

end ProductAndSubspaceLift

/-! ### 4. Continuous Linear Extension on $L^p(\mathbb{R}^d)$ ($1 < p < \infty$) -/

section LpExtension

private lemma stein_wainger_ennreal_lp {d : ℕ} (hd : 0 < d) {α : Fin d → ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin d)} (hγ : IsHomogeneousCurve α γ)
    {p : ℝ≥0∞} (hp1 : 1 < p) (hp_top : p ≠ ∞) :
    ∃ C : ℝ≥0, ∀ f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ),
      MemLp (curvedHilbertTransform γ f) p volume ∧
        eLpNorm (curvedHilbertTransform γ f) p volume ≤
          (C : ℝ≥0∞) * eLpNorm (f : EuclideanSpace ℝ (Fin d) → ℂ) p volume := by
  have hq : 1 < p.toReal := by
    rw [← ENNReal.ofReal_one] at hp1
    exact (ENNReal.ofReal_lt_iff_lt_toReal zero_le_one hp_top).mp hp1
  simpa only [ENNReal.ofReal_toReal hp_top] using
    stein_wainger_homogeneous_curvedHilbert_lp hd hγ hq

private lemma denseRange_schwartz_toLpCLM_complex {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp_top : p ≠ ∞) :
    DenseRange (SchwartzMap.toLpCLM ℂ ℂ p (volume : Measure (EuclideanSpace ℝ (Fin d)))) := by
  have heq : (SchwartzMap.toLpCLM ℂ ℂ p (volume : Measure (EuclideanSpace ℝ (Fin d))) :
      𝓢(EuclideanSpace ℝ (Fin d), ℂ) → Lp ℂ p volume) =
      SchwartzMap.toLpCLM ℝ ℂ p (volume : Measure (EuclideanSpace ℝ (Fin d))) := rfl
  rw [DenseRange, heq]
  exact SchwartzMap.denseRange_toLpCLM hp_top

private lemma schwartz_toLp_curvedHilbert_congr {d : ℕ} (hd : 0 < d) {α : Fin d → ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin d)} (hγ : IsHomogeneousCurve α γ)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) {C : ℝ≥0}
    (hC : ∀ f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ),
      MemLp (curvedHilbertTransform γ f) p volume ∧
        eLpNorm (curvedHilbertTransform γ f) p volume ≤
          (C : ℝ≥0∞) * eLpNorm (f : EuclideanSpace ℝ (Fin d) → ℂ) p volume)
    {f₁ f₂ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)}
    (h12 : SchwartzMap.toLpCLM ℂ ℂ p (volume : Measure (EuclideanSpace ℝ (Fin d))) f₁ =
      SchwartzMap.toLpCLM ℂ ℂ p volume f₂) :
    (hC f₁).1.toLp (curvedHilbertTransform γ f₁) =
      (hC f₂).1.toLp (curvedHilbertTransform γ f₂) := by
  let E := EuclideanSpace ℝ (Fin d)
  let d12 : 𝓢(E, ℂ) := f₁ - f₂
  have hsub_zero : (SchwartzMap.toLpCLM ℂ ℂ p (volume : Measure E)) d12 = 0 := by
    rw [map_sub, h12, sub_self]
  have hnorm0 : eLpNorm (d12 : E → ℂ) p volume = 0 := by
    have h0 : ‖d12.toLp p (volume : Measure E)‖ = 0 := by
      simpa [SchwartzMap.toLpCLM_apply] using congrArg norm hsub_zero
    rw [Lp.norm_def, ENNReal.toReal_eq_zero_iff] at h0
    exact (eLpNorm_congr_ae (d12.coeFn_toLp p volume)).symm.trans
      (h0.resolve_right (Lp.eLpNorm_ne_top _))
  have hH0 : eLpNorm (curvedHilbertTransform γ d12) p volume = 0 :=
    le_antisymm ((hC d12).2.trans (by rw [hnorm0, mul_zero])) zero_le
  have htoLp0 : (hC d12).1.toLp (curvedHilbertTransform γ d12) = 0 := by
    rw [← Lp.norm_eq_zero_iff (zero_lt_one.trans hp1), Lp.norm_toLp, hH0, ENNReal.toReal_zero]
  have hsub_eq : (hC f₁).1.toLp (curvedHilbertTransform γ f₁) -
      (hC f₂).1.toLp (curvedHilbertTransform γ f₂) =
      (hC d12).1.toLp (curvedHilbertTransform γ d12) := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_sub ((hC f₁).1.toLp _) ((hC f₂).1.toLp _),
      (hC f₁).1.coeFn_toLp, (hC f₂).1.coeFn_toLp, (hC d12).1.coeFn_toLp] with x h1 h2 h3 h4
    have hneg : (-f₂ : 𝓢(E, ℂ)) = (-1 : ℂ) • f₂ := by ext y; simp
    have hd12 : curvedHilbertTransform γ (d12 : E → ℂ) x =
        curvedHilbertTransform γ f₁ x - curvedHilbertTransform γ f₂ x := by
      change curvedHilbertTransform γ ((f₁ + (-f₂) : 𝓢(E, ℂ)) : E → ℂ) x = _
      rw [curvedHilbertTransform_schwartz_add hd hγ f₁ (-f₂) x, hneg,
        curvedHilbertTransform_schwartz_smul hd hγ (-1 : ℂ) f₂ x, neg_one_mul, ← sub_eq_add_neg]
    rw [h1, Pi.sub_apply, h2, h3, h4, hd12]
  exact sub_eq_zero.mp (hsub_eq.trans htoLp0)

/-- **Continuous linear extension of the curved Hilbert transform to $L^p(\mathbb{R}^d)$**
($1 < p < \infty$): the unique continuous $\mathbb{C}$-linear operator on
`Lp ℂ p (volume : Measure (EuclideanSpace ℝ (Fin d)))` extending `curvedHilbertTransform γ` from
the dense subspace of Schwartz functions. -/
noncomputable def curvedHilbertCLM {d : ℕ} (hd : 0 < d) {α : Fin d → ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin d)} (hγ : IsHomogeneousCurve α γ)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ∞) :
    Lp ℂ p (volume : Measure (EuclideanSpace ℝ (Fin d))) →L[ℂ]
      Lp ℂ p (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
  let E := EuclideanSpace ℝ (Fin d)
  let hSW := stein_wainger_ennreal_lp hd hγ hp1 hp_top
  let C : ℝ≥0 := hSW.choose
  have hC : ∀ f : 𝓢(E, ℂ), MemLp (curvedHilbertTransform γ f) p volume ∧
      eLpNorm (curvedHilbertTransform γ f) p volume ≤
        (C : ℝ≥0∞) * eLpNorm (f : E → ℂ) p volume := hSW.choose_spec
  let ι : 𝓢(E, ℂ) →L[ℂ] Lp ℂ p (volume : Measure E) := SchwartzMap.toLpCLM ℂ ℂ p volume
  let S : Submodule ℂ (Lp ℂ p (volume : Measure E)) := LinearMap.range ι.toLinearMap
  have hmem : ∀ u : S, ∃ f : 𝓢(E, ℂ), ι f = u.1 := fun u ↦ LinearMap.mem_range.mp u.2
  let T₀_lin : S →ₗ[ℂ] Lp ℂ p (volume : Measure E) :=
    { toFun u := (hC (hmem u).choose).1.toLp (curvedHilbertTransform γ (hmem u).choose)
      map_add' u v := by
        have huv : ι ((hmem u).choose + (hmem v).choose) = (u + v).1 := by
          rw [map_add, (hmem u).choose_spec, (hmem v).choose_spec]; rfl
        rw [schwartz_toLp_curvedHilbert_congr hd hγ hp1 hC
          ((hmem (u + v)).choose_spec.trans huv.symm)]
        apply Lp.ext
        filter_upwards [(hC ((hmem u).choose + (hmem v).choose)).1.coeFn_toLp,
          Lp.coeFn_add ((hC (hmem u).choose).1.toLp _) ((hC (hmem v).choose).1.toLp _),
          (hC (hmem u).choose).1.coeFn_toLp, (hC (hmem v).choose).1.coeFn_toLp]
          with x h1 h2 h3 h4
        rw [h1, h2, Pi.add_apply, h3, h4, curvedHilbertTransform_schwartz_add hd hγ]
      map_smul' c u := by
        have hcu : ι (c • (hmem u).choose) = (c • u).1 := by
          rw [map_smul, (hmem u).choose_spec]; rfl
        rw [RingHom.id_apply, schwartz_toLp_curvedHilbert_congr hd hγ hp1 hC
          ((hmem (c • u)).choose_spec.trans hcu.symm)]
        apply Lp.ext
        filter_upwards [(hC (c • (hmem u).choose)).1.coeFn_toLp,
          Lp.coeFn_smul c ((hC (hmem u).choose).1.toLp _),
          (hC (hmem u).choose).1.coeFn_toLp] with x h1 h2 h3
        rw [h1, h2, Pi.smul_apply, h3, smul_eq_mul, curvedHilbertTransform_schwartz_smul hd hγ] }
  let T₀ : S →L[ℂ] Lp ℂ p (volume : Measure E) :=
    T₀_lin.mkContinuous (C : ℝ) fun u ↦ by
      let f : 𝓢(E, ℂ) := (hmem u).choose
      have hf : ι f = u.1 := (hmem u).choose_spec
      change ‖(hC f).1.toLp (curvedHilbertTransform γ f)‖ ≤ (C : ℝ) * ‖u.1‖
      rw [Lp.norm_toLp, ← hf, show ι f = f.toLp p volume from rfl, Lp.norm_def,
        eLpNorm_congr_ae (f.coeFn_toLp p volume),
        show (C : ℝ) = (C : ℝ≥0∞).toReal from rfl, ← ENNReal.toReal_mul]
      exact ENNReal.toReal_mono
        (ENNReal.mul_ne_top ENNReal.coe_ne_top (f.memLp p volume).eLpNorm_ne_top) (hC f).2
  exact T₀.extend S.subtypeL

/-- On every Schwartz function `f`, `curvedHilbertCLM` agrees almost everywhere with the
pointwise principal-value transform `curvedHilbertTransform γ f`. -/
theorem curvedHilbertCLM_toLp_ae_eq {d : ℕ} (hd : 0 < d) {α : Fin d → ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin d)} (hγ : IsHomogeneousCurve α γ)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ∞)
    (f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    ⇑(curvedHilbertCLM hd hγ p hp1 hp_top (f.toLp p volume)) =ᵐ[volume]
      curvedHilbertTransform γ f := by
  let E := EuclideanSpace ℝ (Fin d)
  let ι : 𝓢(E, ℂ) →L[ℂ] Lp ℂ p (volume : Measure E) := SchwartzMap.toLpCLM ℂ ℂ p volume
  let S : Submodule ℂ (Lp ℂ p (volume : Measure E)) := LinearMap.range ι.toLinearMap
  have hdense : DenseRange S.subtypeL := by
    have hcoe : (S.subtypeL : S → Lp ℂ p (volume : Measure E)) = Subtype.val := rfl
    rw [DenseRange, hcoe, Subtype.range_coe]
    exact denseRange_schwartz_toLpCLM_complex hp_top
  have hind : IsUniformInducing S.subtypeL :=
    (Isometry.of_dist_eq (f := S.subtypeL) fun _ _ ↦ rfl).isUniformInducing
  let u : S := ⟨f.toLp p volume, ⟨f, rfl⟩⟩
  have hext : curvedHilbertCLM hd hγ p hp1 hp_top (f.toLp p volume) =
      curvedHilbertCLM hd hγ p hp1 hp_top (S.subtypeL u) := rfl
  rw [hext]; dsimp only [curvedHilbertCLM]
  rw [ContinuousLinearMap.extend_eq _ hdense hind u]
  let hSW := stein_wainger_ennreal_lp hd hγ hp1 hp_top
  let hC := hSW.choose_spec
  have hmem : ∃ g : 𝓢(E, ℂ), ι g = u.1 := LinearMap.mem_range.mp u.2
  have heq : (hC hmem.choose).1.toLp (curvedHilbertTransform γ hmem.choose) =
      (hC f).1.toLp (curvedHilbertTransform γ f) :=
    schwartz_toLp_curvedHilbert_congr hd hγ hp1 hC hmem.choose_spec
  change ⇑((hC hmem.choose).1.toLp (curvedHilbertTransform γ hmem.choose)) =ᵐ[volume] _
  rw [heq]
  exact (hC f).1.coeFn_toLp

/-- Uniqueness of `curvedHilbertCLM`: any continuous linear operator on $L^p(\mathbb{R}^d)$ that
agrees almost everywhere with `curvedHilbertTransform γ` on all Schwartz functions equals
`curvedHilbertCLM`. -/
theorem curvedHilbertCLM_unique {d : ℕ} (hd : 0 < d) {α : Fin d → ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin d)} (hγ : IsHomogeneousCurve α γ)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ∞)
    (L : Lp ℂ p (volume : Measure (EuclideanSpace ℝ (Fin d))) →L[ℂ]
      Lp ℂ p (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hL : ∀ f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ),
      ⇑(L (f.toLp p volume)) =ᵐ[volume] curvedHilbertTransform γ f) :
    L = curvedHilbertCLM hd hγ p hp1 hp_top := by
  apply ContinuousLinearMap.coeFn_injective
  refine (denseRange_schwartz_toLpCLM_complex (d := d) hp_top).equalizer
    L.continuous (curvedHilbertCLM hd hγ p hp1 hp_top).continuous (funext fun f ↦ ?_)
  exact Lp.ext ((hL f).trans (curvedHilbertCLM_toLp_ae_eq hd hγ p hp1 hp_top f).symm)

/-- Quantitative operator-norm bound for `curvedHilbertCLM`: any `L^p(ℝ^d)` bound constant
`C : ℝ≥0` on Schwartz functions bounds the operator norm `‖curvedHilbertCLM‖ ≤ C`. -/
theorem norm_curvedHilbertCLM_le {d : ℕ} (hd : 0 < d) {α : Fin d → ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin d)} (hγ : IsHomogeneousCurve α γ)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ∞) {C : ℝ≥0}
    (hC : ∀ f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ),
      eLpNorm (curvedHilbertTransform γ f) p volume ≤
        (C : ℝ≥0∞) * eLpNorm (f : EuclideanSpace ℝ (Fin d) → ℂ) p volume) :
    ‖curvedHilbertCLM hd hγ p hp1 hp_top‖ ≤ C := by
  let T := curvedHilbertCLM hd hγ p hp1 hp_top
  refine T.opNorm_le_bound C.coe_nonneg fun g ↦ ?_
  refine (denseRange_schwartz_toLpCLM_complex (d := d) hp_top).induction_on g
    (isClosed_le (continuous_norm.comp T.continuous) (continuous_const.mul continuous_norm))
    fun f ↦ ?_
  change ‖T (f.toLp p volume)‖ ≤ (C : ℝ) * ‖f.toLp p volume‖
  rw [Lp.norm_def, Lp.norm_def,
    eLpNorm_congr_ae (curvedHilbertCLM_toLp_ae_eq hd hγ p hp1 hp_top f),
    eLpNorm_congr_ae (f.coeFn_toLp p volume),
    show (C : ℝ) = (C : ℝ≥0∞).toReal from rfl, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.coe_ne_top (f.memLp p volume).eLpNorm_ne_top) (hC f)

end LpExtension

end MeasureTheory
