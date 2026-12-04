module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.Complex.Annulus.Basic
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Logarithmic Volume Forms and Poincaré Cusp Integrability on Punctured Polydiscs

Near a simple normal-crossings boundary stratum of codimension $k$ on a smooth toroidal
compactification, local analytic charts decompose into a punctured polydisc
$(D^*(R))^k \subseteq \mathbb{C}^k$ times a compact torus-fiber domain in $(\mathbb{C}^\times)^l$.
This module develops punctured discs, punctured polydiscs, and the Poincaré logarithmic cusp
density $\|z\|^{-2} (-\log \|z\|)^{-\alpha}$ on canonical `Mathlib` carriers, proves sharp
integrability criteria and exact closed-form Lebesgue integrals in one and several complex
variables, and provides Fubini-Tonelli product `IntegrableOn` equivalences and compact-annulus
Laurent-monomial helpers for mixed boundary-torus charts.

## Main declarations

- `PaperLib.Toric.puncturedDisc`, `PaperLib.Toric.puncturedPolydisc`,
  `PaperLib.Toric.poincareCuspDensity`, `PaperLib.Toric.poincareCuspDensity_pos`,
  `PaperLib.Toric.poincareCuspDensity_nonneg`.
- `PaperLib.Toric.integrableOn_puncturedDisc_rpow_iff`,
  `PaperLib.Toric.setIntegral_puncturedDisc_rpow`,
  `PaperLib.Toric.integrableOn_puncturedDisc_rpow_sub_two_iff`,
  `PaperLib.Toric.not_integrableOn_puncturedDisc_inv_sq`.
- `PaperLib.Toric.integrableOn_puncturedDisc_poincareCuspDensity_iff`,
  `PaperLib.Toric.setIntegral_puncturedDisc_poincareCuspDensity`,
  `PaperLib.Toric.setIntegral_puncturedDisc_poincareCuspDensity_two`.
- `PaperLib.Toric.integrableOn_prod_mul_iff_of_pos`,
  `PaperLib.Toric.integrableOn_univ_pi_prod_iff_of_pos`, `PaperLib.Toric.setIntegral_univ_pi_prod`.
- `PaperLib.Toric.integrableOn_puncturedPolydisc_rpow_iff`,
  `PaperLib.Toric.setIntegral_puncturedPolydisc_rpow`,
  `PaperLib.Toric.integrableOn_puncturedPolydisc_poincareCuspDensity_iff`,
  `PaperLib.Toric.setIntegral_puncturedPolydisc_poincareCuspDensity`.
- `PaperLib.Toric.integrableOn_annulus_zpow_rpow_mul_inv_sq`,
  `PaperLib.Toric.setIntegral_annulus_zpow_rpow_mul_inv_sq_pos`,
  `PaperLib.Toric.integrableOn_univ_pi_annulus_zpow_rpow_mul_inv_sq`,
  `PaperLib.Toric.setIntegral_univ_pi_annulus_zpow_rpow_mul_inv_sq_pos`.
- `PaperLib.Toric.integrableOn_fin_two_poincareCuspDensity_two_and_not_zero`,
  `PaperLib.Toric.setIntegral_fin_two_poincareCuspDensity_two`.

## References

- A. Ash, D. Mumford, M. Rapoport, Y.-S. Tai, *Smooth Compactifications of Locally Symmetric
  Varieties*, Cambridge University Press, 2010, DOI `10.1017/cbo9780511674693`.
- L. C. Evans, R. F. Gariepy, *Measure Theory and Fine Properties of Functions*, Revised Edition,
  Chapman and Hall/CRC, 2015, DOI `10.1201/b18333`.
- J. R. Munkres, *Analysis on Manifolds*, CRC Press, 2018, DOI `10.1201/9780429494147`.
-/

public section
noncomputable section

namespace PaperLib.Toric

/-! ### Punctured discs, punctured polydiscs, and Poincaré logarithmic cusp density -/

/-- The open punctured disc $D^*(R) = \{z \in \mathbb{C} : 0 < \|z\| < R\}$ of radius $R$ in `ℂ`. -/
def puncturedDisc (R : ℝ) : Set ℂ := Metric.ball 0 R \ {0}

/-- Explicit set-difference formula for `puncturedDisc`. -/
theorem puncturedDisc_def (R : ℝ) : puncturedDisc R = Metric.ball 0 R \ {0} := (rfl)

/-- A complex number `z` belongs to `puncturedDisc R` iff `‖z‖ < R` and `z ≠ 0`. -/
@[simp, grind =]
theorem mem_puncturedDisc_iff {R : ℝ} {z : ℂ} :
    z ∈ puncturedDisc R ↔ ‖z‖ < R ∧ z ≠ 0 := by simp [puncturedDisc_def]

/-- Every point of `puncturedDisc R` has strictly positive complex norm. -/
theorem norm_pos_of_mem_puncturedDisc {R : ℝ} {z : ℂ} (hz : z ∈ puncturedDisc R) : 0 < ‖z‖ :=
  norm_pos_iff.mpr (mem_puncturedDisc_iff.mp hz).2

/-- The punctured disc `puncturedDisc R` is open in `ℂ`. -/
theorem isOpen_puncturedDisc (R : ℝ) : IsOpen (puncturedDisc R) :=
  Metric.isOpen_ball.sdiff isClosed_singleton

/-- The punctured disc `puncturedDisc R` is Borel measurable in `ℂ`. -/
theorem measurableSet_puncturedDisc (R : ℝ) : MeasurableSet (puncturedDisc R) :=
  (isOpen_puncturedDisc R).measurableSet

/-- For positive radius `0 < R`, the punctured disc `puncturedDisc R` is nonempty. -/
theorem puncturedDisc_nonempty_of_pos {R : ℝ} (hR : 0 < R) : (puncturedDisc R).Nonempty := by
  refine ⟨((R / 2 : ℝ) : ℂ), mem_puncturedDisc_iff.mpr ⟨?_, ?_⟩⟩
  · rw [Complex.norm_real, Real.norm_of_nonneg (half_pos hR).le]; exact half_lt_self hR
  · exact Complex.ofReal_ne_zero.mpr (half_pos hR).ne'

/-- Removing the origin preserves Lebesgue measure: `puncturedDisc R =ᵐ[volume] Metric.ball 0 R`. -/
theorem puncturedDisc_ae_eq_ball (R : ℝ) :
    (puncturedDisc R : Set ℂ) =ᵐ[MeasureTheory.volume] Metric.ball 0 R :=
  MeasureTheory.sdiff_null_ae_eq_self (MeasureTheory.measure_singleton (0 : ℂ))

/-- The open punctured polydisc $\prod_{j \in \kappa} D^*(R_j) \subseteq \mathbb{C}^\kappa$. -/
def puncturedPolydisc {κ : Type*} (R : κ → ℝ) : Set (κ → ℂ) :=
  Set.univ.pi fun j ↦ puncturedDisc (R j)

/-- Explicit `Set.univ.pi` formula for `puncturedPolydisc`. -/
theorem puncturedPolydisc_def {κ : Type*} (R : κ → ℝ) :
    puncturedPolydisc R = Set.univ.pi fun j ↦ puncturedDisc (R j) := (rfl)

/-- A tuple `z : κ → ℂ` belongs to `puncturedPolydisc R` iff each coordinate `z j` belongs to
`puncturedDisc (R j)`. -/
@[grind =]
theorem mem_puncturedPolydisc_iff {κ : Type*} {R : κ → ℝ} {z : κ → ℂ} :
    z ∈ puncturedPolydisc R ↔ ∀ j, z j ∈ puncturedDisc (R j) := by simp [puncturedPolydisc_def]

/-- When `κ` is finite, `puncturedPolydisc R` is open in `κ → ℂ`. -/
theorem isOpen_puncturedPolydisc {κ : Type*} [Finite κ] (R : κ → ℝ) :
    IsOpen (puncturedPolydisc R) :=
  isOpen_set_pi Set.finite_univ fun j _ ↦ isOpen_puncturedDisc (R j)

/-- When `κ` is countable, `puncturedPolydisc R` is measurable in `κ → ℂ`. -/
theorem measurableSet_puncturedPolydisc {κ : Type*} [Countable κ] (R : κ → ℝ) :
    MeasurableSet (puncturedPolydisc R) :=
  MeasurableSet.univ_pi fun j ↦ measurableSet_puncturedDisc (R j)

/-- When every radius `R j` is positive, `puncturedPolydisc R` is nonempty. -/
theorem puncturedPolydisc_nonempty_of_pos {κ : Type*} {R : κ → ℝ} (hR : ∀ j, 0 < R j) :
    (puncturedPolydisc R).Nonempty := by
  refine ⟨fun j ↦ ((R j / 2 : ℝ) : ℂ), mem_puncturedPolydisc_iff.mpr fun j ↦ ?_⟩
  rw [mem_puncturedDisc_iff, Complex.norm_real, Real.norm_of_nonneg (half_pos (hR j)).le]
  exact ⟨half_lt_self (hR j), Complex.ofReal_ne_zero.mpr (half_pos (hR j)).ne'⟩

/-- The logarithmic Poincaré cusp density $\|z\|^{-2} (-\log \|z\|)^{-\alpha}$ on `ℂ`. -/
def poincareCuspDensity (α : ℝ) (z : ℂ) : ℝ := ‖z‖ ^ (-2 : ℝ) * (-Real.log ‖z‖) ^ (-α)

/-- Function-level unfolding formula for `poincareCuspDensity`. -/
theorem poincareCuspDensity_def (α : ℝ) :
    poincareCuspDensity α = fun z ↦ ‖z‖ ^ (-2 : ℝ) * (-Real.log ‖z‖) ^ (-α) := (rfl)

/-- Pointwise evaluation of `poincareCuspDensity α` at `z : ℂ`. -/
@[simp, grind =]
theorem poincareCuspDensity_apply (α : ℝ) (z : ℂ) :
    poincareCuspDensity α z = ‖z‖ ^ (-2 : ℝ) * (-Real.log ‖z‖) ^ (-α) := (rfl)

/-- On `puncturedDisc R` with `R ≤ 1`, `0 < -Real.log ‖z‖` and `poincareCuspDensity α z > 0`. -/
theorem poincareCuspDensity_pos {R α : ℝ} {z : ℂ} (hR : R ≤ 1) (hz : z ∈ puncturedDisc R) :
    0 < poincareCuspDensity α z := by
  have hz_pos : 0 < ‖z‖ := norm_pos_of_mem_puncturedDisc hz
  have hlog : 0 < -Real.log ‖z‖ :=
    neg_pos.mpr (Real.log_neg hz_pos ((mem_puncturedDisc_iff.mp hz).1.trans_le hR))
  rw [poincareCuspDensity_apply]
  exact mul_pos (Real.rpow_pos_of_pos hz_pos (-2)) (Real.rpow_pos_of_pos hlog (-α))

/-- On `puncturedDisc R` with `R ≤ 1`, `poincareCuspDensity α` is nonnegative. -/
theorem poincareCuspDensity_nonneg {R α : ℝ} {z : ℂ} (hR : R ≤ 1) (hz : z ∈ puncturedDisc R) :
    0 ≤ poincareCuspDensity α z := (poincareCuspDensity_pos hR hz).le

/-! ### Radial monomial singularity criterion and exact integral on $D^*(R)$ -/

private lemma volume_real_unitBall_complex :
    (MeasureTheory.volume : MeasureTheory.Measure ℂ).real (Metric.ball 0 1) = Real.pi := by
  simp [MeasureTheory.measureReal_def]

/-- For `0 < R` and `α : ℝ`, `z ↦ ‖z‖ ^ α` is integrable on `puncturedDisc R` iff `-2 < α`. -/
theorem integrableOn_puncturedDisc_rpow_iff {R : ℝ} (hR : 0 < R) (α : ℝ) :
    MeasureTheory.IntegrableOn (fun z : ℂ ↦ ‖z‖ ^ α) (puncturedDisc R) MeasureTheory.volume ↔
      -2 < α := by
  rw [MeasureTheory.integrableOn_congr_set_ae (puncturedDisc_ae_eq_ball R),
    TauCeti.integrableOn_norm_rpow_ball_iff (E := ℂ) (mu := MeasureTheory.volume) hR,
    Complex.finrank_real_complex]
  norm_num

/-- Exact Lebesgue integral of `z ↦ ‖z‖ ^ α` over `puncturedDisc R` for `0 < R` and `-2 < α`. -/
theorem setIntegral_puncturedDisc_rpow {R : ℝ} (hR : 0 < R) {α : ℝ} (hα : -2 < α) :
    ∫ z in puncturedDisc R, ‖z‖ ^ α = 2 * Real.pi / (α + 2) * R ^ (α + 2) := by
  have hα' : -(Module.finrank ℝ ℂ : ℝ) < α := by simpa [Complex.finrank_real_complex] using hα
  rw [MeasureTheory.setIntegral_congr_set (puncturedDisc_ae_eq_ball R),
    TauCeti.integral_norm_rpow_ball (E := ℂ) (mu := MeasureTheory.volume) hα' hR.le,
    Complex.finrank_real_complex, volume_real_unitBall_complex]
  push_cast; rw [show (2 : ℝ) + α = α + 2 by ring]; ring

/-- Logarithmic-Haar exponent form: for `0 < R`, `z ↦ ‖z‖ ^ (β - 2)` is integrable on
`puncturedDisc R` iff `0 < β`. -/
theorem integrableOn_puncturedDisc_rpow_sub_two_iff {R : ℝ} (hR : 0 < R) (β : ℝ) :
    MeasureTheory.IntegrableOn (fun z : ℂ ↦ ‖z‖ ^ (β - 2)) (puncturedDisc R)
      MeasureTheory.volume ↔ 0 < β := by
  rw [integrableOn_puncturedDisc_rpow_iff hR]; constructor <;> intro h <;> linarith

/-- Borderline divergence of the logarithmic Haar density `z ↦ ‖z‖ ^ (-2 : ℝ)` on
`puncturedDisc R` (`0 < R`). -/
theorem not_integrableOn_puncturedDisc_inv_sq {R : ℝ} (hR : 0 < R) :
    ¬ MeasureTheory.IntegrableOn (fun z : ℂ ↦ ‖z‖ ^ (-2 : ℝ)) (puncturedDisc R)
      MeasureTheory.volume := by rw [integrableOn_puncturedDisc_rpow_iff hR]; norm_num

/-! ### Poincaré-metric logarithmic cusp criterion and exact volume on $D^*(R)$ -/

private lemma poincare_radial_indicator_eq {R : ℝ} (hR₀ : 0 < R) (α : ℝ) :
    Set.EqOn
      (fun r : ℝ ↦ r ^ (Module.finrank ℝ ℂ - 1) •
        (Set.Iio R).indicator (fun s : ℝ ↦ s ^ (-2 : ℝ) * (-Real.log s) ^ (-α)) r)
      (fun r : ℝ ↦ r⁻¹ • (Set.Iio (Real.log R)).indicator (fun u : ℝ ↦ (-u) ^ (-α)) (Real.log r))
      (Set.Ioi 0) := by
  intro r (hr : 0 < r)
  have hlog : Real.log r < Real.log R ↔ r < R := Real.log_lt_log_iff hr hR₀
  rw [Complex.finrank_real_complex]
  by_cases hrR : r < R
  · simp only [Nat.add_one_sub_one, pow_one, Set.indicator_of_mem (show r ∈ Set.Iio R from hrR),
      Set.indicator_of_mem (show Real.log r ∈ Set.Iio (Real.log R) from hlog.mpr hrR),
      smul_eq_mul, ← mul_assoc]
    congr 1
    calc
      r * r ^ (-2 : ℝ) = r ^ (1 : ℝ) * r ^ (-2 : ℝ) := by rw [Real.rpow_one]
      _ = r ^ ((1 : ℝ) + (-2 : ℝ)) := (Real.rpow_add hr 1 (-2)).symm
      _ = r⁻¹ := by norm_num [Real.rpow_neg_one]
  · have hmem₁ : r ∉ Set.Iio R := hrR
    have hmem₂ : Real.log r ∉ Set.Iio (Real.log R) := fun h ↦ hrR (hlog.mp h)
    simp [Set.indicator_of_notMem hmem₁, Set.indicator_of_notMem hmem₂]

/-- For `0 < R < 1` and `α : ℝ`, `poincareCuspDensity α` is integrable on `puncturedDisc R` iff
`1 < α`. -/
theorem integrableOn_puncturedDisc_poincareCuspDensity_iff {R : ℝ} (hR₀ : 0 < R) (hR₁ : R < 1)
    (α : ℝ) :
    MeasureTheory.IntegrableOn (poincareCuspDensity α) (puncturedDisc R) MeasureTheory.volume ↔
      1 < α := by
  have hlogR : 0 < -Real.log R := neg_pos.mpr (Real.log_neg hR₀ hR₁)
  have hball : MeasureTheory.IntegrableOn (poincareCuspDensity α) (Metric.ball 0 R)
      MeasureTheory.volume ↔ MeasureTheory.Integrable (fun z : ℂ ↦
        (Set.Iio R).indicator (fun s : ℝ ↦ s ^ (-2 : ℝ) * (-Real.log s) ^ (-α)) ‖z‖)
        MeasureTheory.volume := by
    rw [← MeasureTheory.integrable_indicator_iff measurableSet_ball]
    refine MeasureTheory.integrable_congr (Filter.Eventually.of_forall fun z ↦ ?_)
    by_cases hz : ‖z‖ < R <;> simp [poincareCuspDensity, Set.indicator, hz]
  have hneg : MeasureTheory.IntegrableOn (fun u : ℝ ↦ (-u) ^ (-α)) (Set.Iio (Real.log R)) ↔
      MeasureTheory.IntegrableOn (fun t : ℝ ↦ t ^ (-α)) (Set.Ioi (-Real.log R)) := by
    symm
    let m : MeasurableEmbedding fun x : ℝ ↦ -x := (Homeomorph.neg ℝ).measurableEmbedding
    nth_rw 1 [← MeasureTheory.Measure.map_neg_eq_self
      (MeasureTheory.volume : MeasureTheory.Measure ℝ)]
    rw [m.integrableOn_map_iff]
    simp_rw [Function.comp_def, Set.neg_preimage, Set.neg_Ioi, neg_neg]
  rw [MeasureTheory.integrableOn_congr_set_ae (puncturedDisc_ae_eq_ball R), hball,
    MeasureTheory.integrable_fun_norm_addHaar MeasureTheory.volume,
    MeasureTheory.integrableOn_congr_fun (poincare_radial_indicator_eq hR₀ α) measurableSet_Ioi,
    MeasureTheory.integrableOn_comp_log_Ioi_zero,
    MeasureTheory.integrable_indicator_iff measurableSet_Iio, hneg, integrableOn_Ioi_rpow_iff hlogR]
  constructor <;> intro h <;> linarith

/-- Exact Lebesgue integral of `poincareCuspDensity α` over `puncturedDisc R` (`0 < R < 1 < α`). -/
theorem setIntegral_puncturedDisc_poincareCuspDensity {R : ℝ} (hR₀ : 0 < R) (hR₁ : R < 1)
    {α : ℝ} (hα : 1 < α) :
    ∫ z in puncturedDisc R, poincareCuspDensity α z =
      2 * Real.pi / (α - 1) * (-Real.log R) ^ (1 - α) := by
  have hlogR : 0 < -Real.log R := neg_pos.mpr (Real.log_neg hR₀ hR₁)
  have hind : (Metric.ball (0 : ℂ) R).indicator (poincareCuspDensity α) = fun z : ℂ ↦
      (Set.Iio R).indicator (fun s : ℝ ↦ s ^ (-2 : ℝ) * (-Real.log s) ^ (-α)) ‖z‖ := by
    ext z; by_cases hz : ‖z‖ < R <;> simp [poincareCuspDensity, Set.indicator, hz]
  rw [MeasureTheory.setIntegral_congr_set (puncturedDisc_ae_eq_ball R),
    ← MeasureTheory.integral_indicator measurableSet_ball, hind,
    MeasureTheory.integral_fun_norm_addHaar MeasureTheory.volume,
    MeasureTheory.setIntegral_congr_fun measurableSet_Ioi (poincare_radial_indicator_eq hR₀ α),
    MeasureTheory.integral_comp_log_Ioi_zero, MeasureTheory.integral_indicator measurableSet_Iio,
    ← MeasureTheory.integral_Iic_eq_integral_Iio,
    integral_comp_neg_Iic (Real.log R) (fun t : ℝ ↦ t ^ (-α)),
    integral_Ioi_rpow_of_lt (by linarith : -α < -1) hlogR,
    Complex.finrank_real_complex, volume_real_unitBall_complex]
  simp only [nsmul_eq_mul, smul_eq_mul, Nat.cast_ofNat]
  have hα₁ : α - 1 ≠ 0 := sub_ne_zero.mpr hα.ne'
  have hα₂ : 1 - α ≠ 0 := sub_ne_zero.mpr hα.ne
  rw [show -α + 1 = 1 - α by ring]; field_simp [hα₁, hα₂]; ring

/-- Hyperbolic Poincaré cusp area of `puncturedDisc R` (`0 < R < 1`) at exponent `α = 2`. -/
theorem setIntegral_puncturedDisc_poincareCuspDensity_two {R : ℝ} (hR₀ : 0 < R) (hR₁ : R < 1) :
    ∫ z in puncturedDisc R, poincareCuspDensity 2 z = 2 * Real.pi / (-Real.log R) := by
  rw [setIntegral_puncturedDisc_poincareCuspDensity hR₀ hR₁ one_lt_two,
    show (2 : ℝ) - 1 = 1 by ring, show (1 : ℝ) - 2 = -1 by ring, Real.rpow_neg_one, div_one,
    div_eq_mul_inv]

/-! ### Product integrability, normal-crossings polydiscs, and compact annuli -/

/-- On `s ×ˢ t` with `μ s ≠ 0` and `ν t ≠ 0`, `(x, y) ↦ f x * g y` for `f > 0` on `s` and `g > 0`
on `t` is integrable iff both `f` and `g` are integrable on `s` and `t`. -/
theorem integrableOn_prod_mul_iff_of_pos {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : MeasureTheory.Measure α} {ν : MeasureTheory.Measure β}
    [MeasureTheory.SFinite μ] [MeasureTheory.SFinite ν]
    {s : Set α} {t : Set β} {f : α → ℝ} {g : β → ℝ}
    (hs_meas : MeasurableSet s) (ht_meas : MeasurableSet t)
    (hs_ne : μ s ≠ 0) (ht_ne : ν t ≠ 0)
    (hf_pos : ∀ x ∈ s, 0 < f x) (hg_pos : ∀ y ∈ t, 0 < g y) :
    MeasureTheory.IntegrableOn (fun p : α × β ↦ f p.1 * g p.2) (s ×ˢ t) (μ.prod ν) ↔
      MeasureTheory.IntegrableOn f s μ ∧ MeasureTheory.IntegrableOn g t ν := by
  simp only [MeasureTheory.IntegrableOn, ← MeasureTheory.Measure.prod_restrict]
  refine ⟨fun hprod ↦ ?_, fun ⟨hf, hg⟩ ↦ hf.mul_prod hg⟩
  have hμs : μ.restrict s ≠ 0 := fun h ↦ hs_ne (by simpa using congrArg (· Set.univ) h)
  have hνt : ν.restrict t ≠ 0 := fun h ↦ ht_ne (by simpa using congrArg (· Set.univ) h)
  have hf_ae : ∀ᵐ x ∂(μ.restrict s), f x ≠ 0 :=
    (MeasureTheory.ae_restrict_of_forall_mem hs_meas hf_pos).mono fun _ hx ↦ hx.ne'
  have hg_ae : ∀ᵐ y ∂(ν.restrict t), g y ≠ 0 :=
    (MeasureTheory.ae_restrict_of_forall_mem ht_meas hg_pos).mono fun _ hy ↦ hy.ne'
  have : (MeasureTheory.ae (μ.restrict s)).NeBot := MeasureTheory.ae_neBot.mpr hμs
  have : (MeasureTheory.ae (ν.restrict t)).NeBot := MeasureTheory.ae_neBot.mpr hνt
  obtain ⟨y₀, hy₀, hfy⟩ := (hg_ae.and hprod.prod_left_ae).exists
  obtain ⟨x₀, hx₀, hgx⟩ := (hf_ae.and hprod.prod_right_ae).exists
  exact ⟨(hfy.mul_const (g y₀)⁻¹).congr (Filter.Eventually.of_forall fun x ↦
      mul_inv_cancel_right₀ hy₀ (f x)),
    (hgx.const_mul (f x₀)⁻¹).congr (Filter.Eventually.of_forall fun y ↦
      inv_mul_cancel_left₀ hx₀ (g y))⟩

private lemma integrable_fin_nat_prod_iff_of_pos {n : ℕ} {X : Fin n → Type*}
    [∀ i, MeasurableSpace (X i)] {μ : ∀ i, MeasureTheory.Measure (X i)}
    [∀ i, MeasureTheory.SigmaFinite (μ i)] {s : ∀ i, Set (X i)} {f : ∀ i, X i → ℝ}
    (hs_meas : ∀ i, MeasurableSet (s i)) (hs_ne : ∀ i, μ i (s i) ≠ 0)
    (hf_pos : ∀ i, ∀ x ∈ s i, 0 < f i x) :
    MeasureTheory.IntegrableOn (fun x : ∀ i, X i ↦ ∏ i, f i (x i))
      (Set.univ.pi s) (MeasureTheory.Measure.pi μ) ↔
      ∀ i, MeasureTheory.IntegrableOn (f i) (s i) (μ i) := by
  induction n with
  | zero =>
    simp only [MeasureTheory.IntegrableOn, MeasureTheory.Measure.restrict_pi_pi,
      Finset.univ_eq_empty, Finset.prod_empty, IsEmpty.forall_iff,
      MeasureTheory.integrable_const_iff, MeasureTheory.isFiniteMeasure_iff,
      MeasureTheory.Measure.pi_empty_univ, ENNReal.one_lt_top, or_true]
  | succ n ih =>
    let ν : ∀ i, MeasureTheory.Measure (X i) := fun i ↦ (μ i).restrict (s i)
    have hmp := (MeasureTheory.measurePreserving_piFinSuccAbove ν 0).symm
    have hlhs : MeasureTheory.IntegrableOn (fun x : ∀ i, X i ↦ ∏ i, f i (x i))
        (Set.univ.pi s) (MeasureTheory.Measure.pi μ) ↔
        MeasureTheory.IntegrableOn
          (fun p : X 0 × (∀ j : Fin n, X j.succ) ↦ f 0 p.1 * ∏ j : Fin n, f j.succ (p.2 j))
          (s 0 ×ˢ Set.univ.pi (fun j : Fin n ↦ s j.succ))
          ((μ 0).prod (MeasureTheory.Measure.pi fun j : Fin n ↦ μ j.succ)) := by
      simp only [MeasureTheory.IntegrableOn, MeasureTheory.Measure.restrict_pi_pi,
        ← MeasureTheory.Measure.prod_restrict]
      rw [← hmp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)]
      simp_rw [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
        Fin.prod_univ_succ, Fin.insertNth_zero, Fin.zero_succAbove, Function.comp_def]; rfl
    have htail_ne : (MeasureTheory.Measure.pi fun j : Fin n ↦ μ j.succ)
        (Set.univ.pi fun j : Fin n ↦ s j.succ) ≠ 0 := by
      rw [MeasureTheory.Measure.pi_pi]
      exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ hs_ne j.succ
    rw [hlhs, integrableOn_prod_mul_iff_of_pos (hs_meas 0)
        (MeasurableSet.univ_pi fun j ↦ hs_meas j.succ) (hs_ne 0) htail_ne (hf_pos 0)
        (fun y hy ↦ Finset.prod_pos fun j _ ↦ hf_pos j.succ (y j) (hy j trivial)),
      ih (fun j ↦ hs_meas j.succ) (fun j ↦ hs_ne j.succ) (fun j ↦ hf_pos j.succ),
      Fin.forall_fin_succ]

/-- On `Set.univ.pi s` with measurable `s i` of nonzero `SigmaFinite` measure, `x ↦ ∏ i, f i (x i)`
for `f i > 0` on `s i` is integrable iff every factor `f i` is integrable on `s i`. -/
theorem integrableOn_univ_pi_prod_iff_of_pos {ι : Type*} [Fintype ι]
    {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    {μ : ∀ i, MeasureTheory.Measure (X i)} [∀ i, MeasureTheory.SigmaFinite (μ i)]
    {s : ∀ i, Set (X i)} {f : ∀ i, X i → ℝ}
    (hs_meas : ∀ i, MeasurableSet (s i)) (hs_ne : ∀ i, μ i (s i) ≠ 0)
    (hf_pos : ∀ i, ∀ x ∈ s i, 0 < f i x) :
    MeasureTheory.IntegrableOn (fun x : ∀ i, X i ↦ ∏ i, f i (x i))
      (Set.univ.pi s) (MeasureTheory.Measure.pi μ) ↔
      ∀ i, MeasureTheory.IntegrableOn (f i) (s i) (μ i) := by
  let e := (Fintype.equivFin ι).symm
  let ν : ∀ i, MeasureTheory.Measure (X i) := fun i ↦ (μ i).restrict (s i)
  have hlhs : MeasureTheory.IntegrableOn (fun x : ∀ i, X i ↦ ∏ i, f i (x i))
      (Set.univ.pi s) (MeasureTheory.Measure.pi μ) ↔
      MeasureTheory.IntegrableOn (fun y : ∀ j, X (e j) ↦ ∏ j, f (e j) (y j))
        (Set.univ.pi fun j ↦ s (e j)) (MeasureTheory.Measure.pi fun j ↦ μ (e j)) := by
    simp only [MeasureTheory.IntegrableOn, MeasureTheory.Measure.restrict_pi_pi]
    rw [← (MeasureTheory.measurePreserving_piCongrLeft ν e).integrable_comp_emb
      (MeasurableEquiv.measurableEmbedding _)]
    simp_rw [← e.prod_comp, MeasurableEquiv.coe_piCongrLeft, Function.comp_def,
      Equiv.piCongrLeft_apply_apply]; rfl
  rw [hlhs, integrable_fin_nat_prod_iff_of_pos (fun j ↦ hs_meas (e j))
    (fun j ↦ hs_ne (e j)) (fun j ↦ hf_pos (e j))]
  refine ⟨fun h i ↦ ?_, fun h j ↦ h (e j)⟩
  have hi := h (e.symm i); rwa [e.apply_symm_apply] at hi

/-- Set-integral Fubini factorization over `Set.univ.pi s` in `MeasureTheory.Measure.pi μ`. -/
theorem setIntegral_univ_pi_prod {ι : Type*} [Fintype ι]
    {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    {μ : ∀ i, MeasureTheory.Measure (X i)} [∀ i, MeasureTheory.SigmaFinite (μ i)]
    (s : ∀ i, Set (X i)) (f : ∀ i, X i → ℝ) :
    ∫ x in Set.univ.pi s, (∏ i, f i (x i)) ∂MeasureTheory.Measure.pi μ =
      ∏ i, ∫ x in s i, f i x ∂μ i := by
  rw [MeasureTheory.Measure.restrict_pi_pi, MeasureTheory.integral_fintype_prod_eq_prod]

section Polydisc
variable {κ : Type*} [Fintype κ]

/-- Multi-dimensional radial monomial criterion on `puncturedPolydisc R` (`0 < R j`). -/
theorem integrableOn_puncturedPolydisc_rpow_iff {R : κ → ℝ} (hR : ∀ j, 0 < R j) (α : κ → ℝ) :
    MeasureTheory.IntegrableOn (fun z : κ → ℂ ↦ ∏ j, ‖z j‖ ^ α j)
      (puncturedPolydisc R) MeasureTheory.volume ↔ ∀ j, -2 < α j := by
  have hs_ne : ∀ j, MeasureTheory.volume (puncturedDisc (R j)) ≠ 0 :=
    fun j ↦ ((isOpen_puncturedDisc (R j)).measure_pos MeasureTheory.volume
      (puncturedDisc_nonempty_of_pos (hR j))).ne'
  have hf_pos : ∀ j, ∀ w ∈ puncturedDisc (R j), 0 < ‖w‖ ^ α j :=
    fun j w hw ↦ Real.rpow_pos_of_pos (norm_pos_of_mem_puncturedDisc hw) (α j)
  rw [puncturedPolydisc_def, MeasureTheory.volume_pi,
    integrableOn_univ_pi_prod_iff_of_pos (fun j ↦ measurableSet_puncturedDisc (R j)) hs_ne hf_pos]
  exact forall_congr' fun j ↦ integrableOn_puncturedDisc_rpow_iff (hR j) (α j)

/-- Exact Lebesgue integral of `z ↦ ∏ j, ‖z j‖ ^ α j` over `puncturedPolydisc R`. -/
theorem setIntegral_puncturedPolydisc_rpow {R : κ → ℝ} (hR : ∀ j, 0 < R j)
    {α : κ → ℝ} (hα : ∀ j, -2 < α j) :
    ∫ z in puncturedPolydisc R, (∏ j, ‖z j‖ ^ α j) =
      ∏ j, (2 * Real.pi / (α j + 2) * R j ^ (α j + 2)) := by
  rw [puncturedPolydisc_def, MeasureTheory.volume_pi,
    setIntegral_univ_pi_prod _ (fun j w ↦ ‖w‖ ^ α j)]
  exact Finset.prod_congr rfl fun j _ ↦ setIntegral_puncturedDisc_rpow (hR j) (hα j)

/-- Multi-dimensional Poincaré cusp criterion on `puncturedPolydisc R` (`0 < R j < 1`). -/
theorem integrableOn_puncturedPolydisc_poincareCuspDensity_iff {R : κ → ℝ}
    (hR₀ : ∀ j, 0 < R j) (hR₁ : ∀ j, R j < 1) (α : κ → ℝ) :
    MeasureTheory.IntegrableOn (fun z : κ → ℂ ↦ ∏ j, poincareCuspDensity (α j) (z j))
      (puncturedPolydisc R) MeasureTheory.volume ↔ ∀ j, 1 < α j := by
  have hs_ne : ∀ j, MeasureTheory.volume (puncturedDisc (R j)) ≠ 0 :=
    fun j ↦ ((isOpen_puncturedDisc (R j)).measure_pos MeasureTheory.volume
      (puncturedDisc_nonempty_of_pos (hR₀ j))).ne'
  have hf_pos : ∀ j, ∀ w ∈ puncturedDisc (R j), 0 < poincareCuspDensity (α j) w :=
    fun j _ hw ↦ poincareCuspDensity_pos (hR₁ j).le hw
  rw [puncturedPolydisc_def, MeasureTheory.volume_pi,
    integrableOn_univ_pi_prod_iff_of_pos (fun j ↦ measurableSet_puncturedDisc (R j)) hs_ne hf_pos]
  exact forall_congr' fun j ↦
    integrableOn_puncturedDisc_poincareCuspDensity_iff (hR₀ j) (hR₁ j) (α j)

/-- Exact Lebesgue integral of `z ↦ ∏ j, poincareCuspDensity (α j) (z j)` over
`puncturedPolydisc R` (`0 < R j < 1 < α j`). -/
theorem setIntegral_puncturedPolydisc_poincareCuspDensity {R : κ → ℝ}
    (hR₀ : ∀ j, 0 < R j) (hR₁ : ∀ j, R j < 1) {α : κ → ℝ} (hα : ∀ j, 1 < α j) :
    ∫ z in puncturedPolydisc R, (∏ j, poincareCuspDensity (α j) (z j)) =
      ∏ j, (2 * Real.pi / (α j - 1) * (-Real.log (R j)) ^ (1 - α j)) := by
  rw [puncturedPolydisc_def, MeasureTheory.volume_pi,
    setIntegral_univ_pi_prod _ (fun j w ↦ poincareCuspDensity (α j) w)]
  exact Finset.prod_congr rfl fun j _ ↦
    setIntegral_puncturedDisc_poincareCuspDensity (hR₀ j) (hR₁ j) (hα j)

end Polydisc

/-! ### Compact-annulus Laurent-monomial integrability and positivity -/

/-- On an open complex annulus `Metric.ball 0 r₂ \ Metric.closedBall 0 r₁` with `0 < r₁ < r₂`,
`u ↦ ‖u ^ k‖ ^ p * ‖u‖ ^ (-2 : ℝ)` is integrable for every `k : ℤ` and `p : ℝ`. -/
theorem integrableOn_annulus_zpow_rpow_mul_inv_sq {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr : r₁ < r₂)
    (k : ℤ) (p : ℝ) :
    MeasureTheory.IntegrableOn (fun u : ℂ ↦ ‖u ^ k‖ ^ p * ‖u‖ ^ (-2 : ℝ))
      (Metric.ball 0 r₂ \ Metric.closedBall 0 r₁) MeasureTheory.volume := by
  set U : Set ℂ := Metric.ball 0 r₂ \ Metric.closedBall 0 r₁
  have hK_compact : IsCompact (closure U) :=
    (Metric.isBounded_ball.subset Set.sdiff_subset).isCompact_closure
  have hclosure : closure U = Metric.closedBall (0 : ℂ) r₂ \ Metric.ball 0 r₁ :=
    TauCeti.Complex.closure_ball_diff_closedBall hr₁.le hr
  have hcont : ContinuousOn (fun u : ℂ ↦ ‖u ^ k‖ ^ p * ‖u‖ ^ (-2 : ℝ)) (closure U) := by
    intro u hu
    rw [hclosure, Set.mem_sdiff, mem_ball_zero_iff, not_lt] at hu
    have hu_pos : 0 < ‖u‖ := lt_of_lt_of_le hr₁ hu.2
    have hu_ne : u ≠ 0 := norm_ne_zero_iff.mp hu_pos.ne'
    have huk_ne : ‖u ^ k‖ ≠ 0 := norm_ne_zero_iff.mpr (zpow_ne_zero k hu_ne)
    exact ((((continuousAt_id.zpow₀ k (Or.inl hu_ne)).norm).rpow_const (Or.inl huk_ne)).mul
      ((continuousAt_id.norm).rpow_const (Or.inl hu_pos.ne'))).continuousWithinAt
  exact (hcont.integrableOn_compact hK_compact).mono_set subset_closure

/-- On an open complex annulus `Metric.ball 0 r₂ \ Metric.closedBall 0 r₁` with `0 < r₁ < r₂`,
the integral of `u ↦ ‖u ^ k‖ ^ p * ‖u‖ ^ (-2 : ℝ)` is strictly positive. -/
theorem setIntegral_annulus_zpow_rpow_mul_inv_sq_pos {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr : r₁ < r₂)
    (k : ℤ) (p : ℝ) :
    0 < ∫ u : ℂ in Metric.ball 0 r₂ \ Metric.closedBall 0 r₁, ‖u ^ k‖ ^ p * ‖u‖ ^ (-2 : ℝ) := by
  set U : Set ℂ := Metric.ball 0 r₂ \ Metric.closedBall 0 r₁
  have hU_open : IsOpen U := Metric.isOpen_ball.sdiff Metric.isClosed_closedBall
  have hU_pos : ∀ u ∈ U, 0 < ‖u ^ k‖ ^ p * ‖u‖ ^ (-2 : ℝ) := by
    intro u hu
    rw [Set.mem_sdiff, mem_closedBall_zero_iff, not_le] at hu
    have hu_pos : 0 < ‖u‖ := hr₁.trans hu.2
    have huk_pos : 0 < ‖u ^ k‖ := norm_pos_iff.mpr (zpow_ne_zero k (norm_pos_iff.mp hu_pos))
    exact mul_pos (Real.rpow_pos_of_pos huk_pos p) (Real.rpow_pos_of_pos hu_pos (-2))
  rw [MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae
    ((MeasureTheory.ae_restrict_of_forall_mem hU_open.measurableSet hU_pos).mono fun _ h ↦ h.le)
    (integrableOn_annulus_zpow_rpow_mul_inv_sq hr₁ hr k p),
    Set.inter_eq_right.mpr fun u hu ↦ (hU_pos u hu).ne']
  have hmid₁ : r₁ < (r₁ + r₂) / 2 := by linarith
  have hmid₂ : (r₁ + r₂) / 2 < r₂ := by linarith
  have hnorm : ‖(((r₁ + r₂) / 2 : ℝ) : ℂ)‖ = (r₁ + r₂) / 2 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (hr₁.trans hmid₁).le]
  refine hU_open.measure_pos MeasureTheory.volume ⟨(((r₁ + r₂) / 2 : ℝ) : ℂ), ?_⟩
  simp only [U, Set.mem_sdiff, mem_ball_zero_iff, mem_closedBall_zero_iff, not_le, hnorm]
  exact ⟨hmid₂, hmid₁⟩

/-- Product of Laurent-monomial norm weights is integrable on a finite product of open annuli. -/
theorem integrableOn_univ_pi_annulus_zpow_rpow_mul_inv_sq {κ : Type*} [Fintype κ]
    {r₁ r₂ : κ → ℝ} (hr₁ : ∀ j, 0 < r₁ j) (hr : ∀ j, r₁ j < r₂ j) (k : κ → ℤ) (p : ℝ) :
    MeasureTheory.IntegrableOn (fun u : κ → ℂ ↦ ∏ j, (‖u j ^ k j‖ ^ p * ‖u j‖ ^ (-2 : ℝ)))
      (Set.univ.pi fun j ↦ Metric.ball 0 (r₂ j) \ Metric.closedBall 0 (r₁ j))
      MeasureTheory.volume := by
  rw [MeasureTheory.IntegrableOn, MeasureTheory.volume_pi, MeasureTheory.Measure.restrict_pi_pi]
  exact MeasureTheory.Integrable.fintype_prod fun j ↦
    integrableOn_annulus_zpow_rpow_mul_inv_sq (hr₁ j) (hr j) (k j) p

/-- Product of Laurent-monomial norm weights has strictly positive integral on a finite product of
open annuli. -/
theorem setIntegral_univ_pi_annulus_zpow_rpow_mul_inv_sq_pos {κ : Type*} [Fintype κ]
    {r₁ r₂ : κ → ℝ} (hr₁ : ∀ j, 0 < r₁ j) (hr : ∀ j, r₁ j < r₂ j) (k : κ → ℤ) (p : ℝ) :
    0 < ∫ u : κ → ℂ in Set.univ.pi (fun j ↦ Metric.ball 0 (r₂ j) \ Metric.closedBall 0 (r₁ j)),
      ∏ j, (‖u j ^ k j‖ ^ p * ‖u j‖ ^ (-2 : ℝ)) := by
  rw [MeasureTheory.volume_pi,
    setIntegral_univ_pi_prod _ (fun j w ↦ ‖w ^ k j‖ ^ p * ‖w‖ ^ (-2 : ℝ))]
  exact Finset.prod_pos fun j _ ↦
    setIntegral_annulus_zpow_rpow_mul_inv_sq_pos (hr₁ j) (hr j) (k j) p

/-! ### Nontrivial two-dimensional cusp witnesses on `Fin 2 → ℂ` -/

/-- On the nontrivial punctured bidisc $(D^*(1/2))^2 \subseteq \mathbb{C}^2$, the Poincaré cusp
density (`α = 2`) is integrable whereas the logarithmic Haar density (`α = 0`) is not. -/
theorem integrableOn_fin_two_poincareCuspDensity_two_and_not_zero :
    Nontrivial (Fin 2 → ℂ) ∧
      MeasureTheory.IntegrableOn (fun z : Fin 2 → ℂ ↦ ∏ j, poincareCuspDensity 2 (z j))
        (puncturedPolydisc fun _ : Fin 2 ↦ (1 / 2 : ℝ)) MeasureTheory.volume ∧
      ¬ MeasureTheory.IntegrableOn (fun z : Fin 2 → ℂ ↦ ∏ j, poincareCuspDensity 0 (z j))
        (puncturedPolydisc fun _ : Fin 2 ↦ (1 / 2 : ℝ)) MeasureTheory.volume := by
  have hR₀ : ∀ _ : Fin 2, (0 : ℝ) < 1 / 2 := fun _ ↦ by norm_num
  have hR₁ : ∀ _ : Fin 2, (1 / 2 : ℝ) < 1 := fun _ ↦ by norm_num
  refine ⟨inferInstance, ?_, ?_⟩
  · rw [integrableOn_puncturedPolydisc_poincareCuspDensity_iff hR₀ hR₁]; exact fun _ ↦ one_lt_two
  · rw [integrableOn_puncturedPolydisc_poincareCuspDensity_iff hR₀ hR₁]
    exact fun h ↦ by linarith [h 0]

/-- Exact finite hyperbolic Poincaré cusp volume $(2\pi / \log 2)^2$ of $(D^*(1/2))^2$. -/
theorem setIntegral_fin_two_poincareCuspDensity_two :
    ∫ z in puncturedPolydisc (fun _ : Fin 2 ↦ (1 / 2 : ℝ)),
      (∏ j, poincareCuspDensity 2 (z j)) = (2 * Real.pi / Real.log 2) ^ 2 := by
  have hR₀ : ∀ _ : Fin 2, (0 : ℝ) < 1 / 2 := fun _ ↦ by norm_num
  have hR₁ : ∀ _ : Fin 2, (1 / 2 : ℝ) < 1 := fun _ ↦ by norm_num
  rw [setIntegral_puncturedPolydisc_poincareCuspDensity hR₀ hR₁ (fun _ ↦ one_lt_two)]
  simp only [Fin.prod_univ_two, show (2 : ℝ) - 1 = 1 by ring, show (1 : ℝ) - 2 = -1 by ring,
    one_div, Real.log_inv, neg_neg, Real.rpow_neg_one, div_one]
  ring

end PaperLib.Toric
