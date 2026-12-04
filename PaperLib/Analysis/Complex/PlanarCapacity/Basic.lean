module

public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.Sobolev.W1p.SobolevEmbedding
import TauCeti.MeasureTheory.Integral.Dilation

/-!
# Planar Sobolev $q$-Capacity

Sobolev $q$-capacity on `ℂ` (`1 < q < 2`): admissibility via smooth compactly supported
cutoff functions equal to `1` on a set, extended and real-valued $q$-capacity
(`PaperLib.Complex.eQCapacity`, `PaperLib.Complex.qCapacity`), translation invariance, dilation
and ball scaling $\Gamma_q(B(a, r)) = r^{2 - q} \Gamma_q(B(0, 1))$, the planar
Gagliardo–Nirenberg–Sobolev inequality on $C_c^1(\mathbb{C}, \mathbb{R})$, finiteness on balls,
strict positivity of the unit-ball capacity for $1 \le q < 2$, and active positive and negative
witnesses.

## Main declarations
* `PaperLib.Complex.IsQCapacityAdmissible`, `PaperLib.Complex.isQCapacityAdmissible_def`,
  `PaperLib.Complex.isQCapacityAdmissible_iff`,
  `PaperLib.Complex.isQCapacityAdmissible_zero_empty`,
  `PaperLib.Complex.isQCapacityAdmissible_mono`,
  `PaperLib.Complex.isQCapacityAdmissible_contDiffBump`,
  `PaperLib.Complex.exists_isQCapacityAdmissible_of_isBounded`,
  `PaperLib.Complex.isQCapacityAdmissible_comp_add_right`,
  `PaperLib.Complex.isQCapacityAdmissible_comp_inv_smul`.
* `PaperLib.Complex.eQCapacity`, `PaperLib.Complex.qCapacity`, `PaperLib.Complex.eQCapacity_def`,
  `PaperLib.Complex.qCapacity_def`, `PaperLib.Complex.qCapacity_nonneg`,
  `PaperLib.Complex.eQCapacity_le_of_isQCapacityAdmissible`, `PaperLib.Complex.le_eQCapacity`,
  `PaperLib.Complex.eQCapacity_eq_top_of_nonpos`, `PaperLib.Complex.eQCapacity_empty`,
  `PaperLib.Complex.qCapacity_empty`, `PaperLib.Complex.eQCapacity_mono`,
  `PaperLib.Complex.qCapacity_mono`, `PaperLib.Complex.qCapacity_le_integral_fderiv_rpow`.
* `PaperLib.Complex.eQCapacity_image_add`, `PaperLib.Complex.qCapacity_image_add`,
  `PaperLib.Complex.eQCapacity_image_smul`, `PaperLib.Complex.qCapacity_image_smul`,
  `PaperLib.Complex.eQCapacity_ball`, `PaperLib.Complex.qCapacity_ball`,
  `PaperLib.Complex.eQCapacity_closedBall`, `PaperLib.Complex.qCapacity_closedBall`,
  `PaperLib.Complex.eQCapacity_lt_top_of_isBounded`,
  `PaperLib.Complex.eQCapacity_lt_top_iff_isBounded`, `PaperLib.Complex.eQCapacity_ball_lt_top`,
  `PaperLib.Complex.eQCapacity_closedBall_lt_top`.
* `PaperLib.Complex.planar_sobolev_eLpNorm_le`,
  `PaperLib.Complex.integral_rpow_sobolev_le_of_contDiff_hasCompactSupport`.
* `PaperLib.Complex.le_qCapacity_ball_unit`, `PaperLib.Complex.qCapacity_ball_pos`,
  `PaperLib.Complex.eQCapacity_singleton`, `PaperLib.Complex.qCapacity_singleton`,
  `PaperLib.Complex.eQCapacity_ball_eq_zero_of_two_lt`, `PaperLib.Complex.eQCapacity_univ_eq_top`,
  `PaperLib.Complex.qCapacity_ball_three_halves_pos`,
  `PaperLib.Complex.not_isQCapacityAdmissible_const_one`.

## References
* D. R. Adams and L. I. Hedberg, *Function Spaces and Potential Theory*, Grundlehren der
  mathematischen Wissenschaften 314, Springer, 1996, `doi:10.1007/978-3-662-03282-4`.
* L. C. Evans and R. F. Gariepy, *Measure Theory and Fine Properties of Functions*, Revised
  Edition, CRC Press, 2015, `doi:10.1201/b18333`.
* V. Maz'ya, *Sobolev Spaces*, Springer, 2011, `doi:10.1007/978-3-642-15564-2`.
* V. G. Maz'ya and V. P. Khavin, *Non-linear Potential Theory*, Russian Mathematical Surveys 27
  (1972), 71–148, `doi:10.1070/rm1972v027n06abeh001393`.
* N. G. Meyers, *A Theory of Capacities for Potentials of Functions in Lebesgue Classes*,
  Mathematica Scandinavica (1970), `doi:10.7146/math.scand.a-10981`.
-/

public section

noncomputable section

open Complex MeasureTheory Metric Set Filter TopologicalSpace Module
open scoped ContDiff ENNReal Gradient NNReal Topology

namespace PaperLib.Complex

/-! ### Admissible functions and $q$-capacity -/

/-- A function `u : ℂ → ℝ` is admissible for planar Sobolev $q$-capacity of `E ⊆ ℂ` when it is
`C^∞`, compactly supported, and identically `1` on `E`. -/
def IsQCapacityAdmissible (E : Set ℂ) (u : ℂ → ℝ) : Prop :=
  ContDiff ℝ ∞ u ∧ HasCompactSupport u ∧ ∀ z ∈ E, u z = 1

/-- Definitional unfolding lemma for `PaperLib.Complex.IsQCapacityAdmissible`. -/
theorem isQCapacityAdmissible_def (E : Set ℂ) (u : ℂ → ℝ) :
    IsQCapacityAdmissible E u ↔ ContDiff ℝ ∞ u ∧ HasCompactSupport u ∧ ∀ z ∈ E, u z = 1 :=
  Iff.rfl

/-- Characterization of `PaperLib.Complex.IsQCapacityAdmissible`. -/
theorem isQCapacityAdmissible_iff (E : Set ℂ) (u : ℂ → ℝ) :
    IsQCapacityAdmissible E u ↔ ContDiff ℝ ∞ u ∧ HasCompactSupport u ∧ ∀ z ∈ E, u z = 1 :=
  Iff.rfl

/-- The zero function is capacity-admissible for the empty set. -/
theorem isQCapacityAdmissible_zero_empty : IsQCapacityAdmissible ∅ (0 : ℂ → ℝ) :=
  ⟨contDiff_const, HasCompactSupport.zero, fun _ hz ↦ False.elim hz⟩

/-- Admissibility is antitone with respect to set inclusion. -/
theorem isQCapacityAdmissible_mono {E F : Set ℂ} {u : ℂ → ℝ} (hEF : E ⊆ F)
    (hu : IsQCapacityAdmissible F u) : IsQCapacityAdmissible E u :=
  ⟨hu.1, hu.2.1, fun z hz ↦ hu.2.2 z (hEF hz)⟩

/-- Any `ContDiffBump a` on `ℂ` is capacity-admissible for `closedBall a χ.rIn`. -/
theorem isQCapacityAdmissible_contDiffBump {a : ℂ} (χ : ContDiffBump a) :
    IsQCapacityAdmissible (closedBall a χ.rIn) χ :=
  ⟨χ.contDiff, χ.hasCompactSupport, fun _ hz ↦ χ.one_of_mem_closedBall hz⟩

/-- Every bounded subset of `ℂ` admits a smooth compactly supported cutoff equal to `1` on it. -/
theorem exists_isQCapacityAdmissible_of_isBounded {E : Set ℂ} (hE : Bornology.IsBounded E) :
    ∃ u : ℂ → ℝ, IsQCapacityAdmissible E u := by
  obtain ⟨R, hRpos, hRE⟩ := hE.subset_closedBall_lt 0 (0 : ℂ)
  let χ : ContDiffBump (0 : ℂ) := ⟨R, R + 1, hRpos, lt_add_one R⟩
  exact ⟨χ, isQCapacityAdmissible_mono hRE (isQCapacityAdmissible_contDiffBump χ)⟩

/-- Extended-real planar Sobolev $q$-capacity of `E ⊆ ℂ`, defined as the infimum of
`∫⁻ z, ‖fderiv ℝ u z‖ₑ ^ q ∂volume` over smooth compactly supported `u` equal to `1` on `E`. -/
def eQCapacity (q : ℝ) (E : Set ℂ) : ℝ≥0∞ :=
  ⨅ (u : ℂ → ℝ) (_ : IsQCapacityAdmissible E u), ∫⁻ z : ℂ, ‖fderiv ℝ u z‖ₑ ^ q ∂volume

/-- Definitional formula for `PaperLib.Complex.eQCapacity`. -/
theorem eQCapacity_def (q : ℝ) (E : Set ℂ) :
    eQCapacity q E =
      ⨅ (u : ℂ → ℝ) (_ : IsQCapacityAdmissible E u), ∫⁻ z : ℂ, ‖fderiv ℝ u z‖ₑ ^ q ∂volume := by
  rw [eQCapacity]

/-- Real-valued planar Sobolev $q$-capacity of `E ⊆ ℂ`. -/
def qCapacity (q : ℝ) (E : Set ℂ) : ℝ :=
  (eQCapacity q E).toReal

/-- Definitional formula for `PaperLib.Complex.qCapacity`. -/
theorem qCapacity_def (q : ℝ) (E : Set ℂ) : qCapacity q E = (eQCapacity q E).toReal := by
  rw [qCapacity]

/-- The real-valued planar $q$-capacity is nonnegative. -/
theorem qCapacity_nonneg (q : ℝ) (E : Set ℂ) : 0 ≤ qCapacity q E :=
  ENNReal.toReal_nonneg

/-- Any admissible function `u` for `E` gives an upper bound on `eQCapacity q E`. -/
theorem eQCapacity_le_of_isQCapacityAdmissible (q : ℝ) {E : Set ℂ} {u : ℂ → ℝ}
    (hu : IsQCapacityAdmissible E u) :
    eQCapacity q E ≤ ∫⁻ z : ℂ, ‖fderiv ℝ u z‖ₑ ^ q ∂volume :=
  iInf_le_of_le u <| iInf_le_of_le hu le_rfl

/-- Lower-bound principle for `PaperLib.Complex.eQCapacity`. -/
theorem le_eQCapacity {q : ℝ} {E : Set ℂ} {c : ℝ≥0∞}
    (hc : ∀ u, IsQCapacityAdmissible E u → c ≤ ∫⁻ z : ℂ, ‖fderiv ℝ u z‖ₑ ^ q ∂volume) :
    c ≤ eQCapacity q E :=
  le_iInf fun u ↦ le_iInf fun hu ↦ hc u hu

/-- For `q ≤ 0`, every compactly supported function has infinite `‖fderiv ℝ u z‖ₑ ^ q` integral
(since `0 ^ 0 = 1` and `0 ^ q = ⊤` for `q < 0` on `ℝ≥0∞`), so `eQCapacity q E = ⊤`. -/
theorem eQCapacity_eq_top_of_nonpos {q : ℝ} (hq : q ≤ 0) (E : Set ℂ) :
    eQCapacity q E = ⊤ := by
  refine eq_top_iff.mpr (le_eQCapacity fun u hu ↦ ?_)
  rcases eq_or_lt_of_le hq with rfl | hq_neg
  · simp [measure_univ_of_isAddLeftInvariant (volume : Measure ℂ)]
  · have hcompl : volume (tsupport u)ᶜ = ⊤ := by
      rw [measure_compl (isClosed_tsupport u).measurableSet hu.2.1.isCompact.measure_lt_top.ne,
        measure_univ_of_isAddLeftInvariant (volume : Measure ℂ),
        ENNReal.top_sub hu.2.1.isCompact.measure_lt_top.ne]
    calc (⊤ : ℝ≥0∞)
        = ∫⁻ _ in (tsupport u)ᶜ, (⊤ : ℝ≥0∞) ∂volume := by
          rw [setLIntegral_const, hcompl, ENNReal.top_mul (by simp)]
      _ ≤ ∫⁻ z in (tsupport u)ᶜ, ‖fderiv ℝ u z‖ₑ ^ q ∂volume := by
          refine setLIntegral_mono (by fun_prop) fun z hz ↦ ?_
          rw [fderiv_of_notMem_tsupport ℝ hz, eNorm_eq_nnNorm, nnNorm_zero, ENNReal.coe_zero,
            ENNReal.zero_rpow_of_neg hq_neg]
      _ ≤ ∫⁻ z : ℂ, ‖fderiv ℝ u z‖ₑ ^ q ∂volume := setLIntegral_le_lintegral _ _

@[simp]
theorem eQCapacity_empty {q : ℝ} (hq : 0 < q) : eQCapacity q ∅ = 0 := by
  refine le_antisymm ?_ zero_le
  refine (eQCapacity_le_of_isQCapacityAdmissible q isQCapacityAdmissible_zero_empty).trans_eq ?_
  simp [eNorm_eq_nnNorm, ENNReal.zero_rpow_of_pos hq]

@[simp]
theorem qCapacity_empty {q : ℝ} (hq : 0 < q) : qCapacity q ∅ = 0 := by
  rw [qCapacity_def, eQCapacity_empty hq, ENNReal.toReal_zero]

/-- Extended planar $q$-capacity is monotone with respect to set inclusion. -/
theorem eQCapacity_mono (q : ℝ) {E F : Set ℂ} (hEF : E ⊆ F) :
    eQCapacity q E ≤ eQCapacity q F :=
  le_eQCapacity fun _ hu ↦
    eQCapacity_le_of_isQCapacityAdmissible q (isQCapacityAdmissible_mono hEF hu)

/-- Real planar $q$-capacity is monotone on sets of finite capacity. -/
theorem qCapacity_mono {q : ℝ} {E F : Set ℂ} (hEF : E ⊆ F) (hF : eQCapacity q F ≠ ⊤) :
    qCapacity q E ≤ qCapacity q F :=
  ENNReal.toReal_mono hF (eQCapacity_mono q hEF)

private lemma integrable_norm_fderiv_rpow {q : ℝ} (hq : 0 < q) {u : ℂ → ℝ}
    (hu : ContDiff ℝ 1 u) (hus : HasCompactSupport u) :
    Integrable (fun z : ℂ ↦ ‖fderiv ℝ u z‖ ^ q) volume := by
  have hcont : Continuous (fun z : ℂ ↦ ‖fderiv ℝ u z‖ ^ q) :=
    (hu.continuous_fderiv one_ne_zero).norm.rpow_const fun _ ↦ Or.inr hq.le
  have hsupp : HasCompactSupport (fun z : ℂ ↦ ‖fderiv ℝ u z‖ ^ q) :=
    (hus.fderiv ℝ).norm.comp_left (g := (· ^ q)) (Real.zero_rpow hq.ne')
  exact hcont.integrable_of_hasCompactSupport hsupp

private lemma lintegral_enorm_fderiv_rpow_eq_ofReal {q : ℝ} (hq : 0 < q) {u : ℂ → ℝ}
    (hu : ContDiff ℝ 1 u) (hus : HasCompactSupport u) :
    ∫⁻ z : ℂ, ‖fderiv ℝ u z‖ₑ ^ q ∂volume =
      ENNReal.ofReal (∫ z : ℂ, ‖fderiv ℝ u z‖ ^ q ∂volume) := by
  have hint := integrable_norm_fderiv_rpow hq hu hus
  have hfun : (fun z : ℂ ↦ ‖fderiv ℝ u z‖ₑ ^ q) =
      fun z : ℂ ↦ ENNReal.ofReal (‖fderiv ℝ u z‖ ^ q) := funext fun z ↦ by
    rw [← ofReal_norm, ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq.le]
  rw [hfun]
  exact (ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦
    Real.rpow_nonneg (norm_nonneg _) _)).symm

/-- For `q > 0`, any admissible function `u` for `E` bounds `qCapacity q E` by the Bochner integral
`∫ z, ‖fderiv ℝ u z‖ ^ q ∂volume`. -/
theorem qCapacity_le_integral_fderiv_rpow {q : ℝ} (hq : 0 < q) {E : Set ℂ} {u : ℂ → ℝ}
    (hu : IsQCapacityAdmissible E u) :
    qCapacity q E ≤ ∫ z : ℂ, ‖fderiv ℝ u z‖ ^ q ∂volume := by
  have hle := eQCapacity_le_of_isQCapacityAdmissible q hu
  rw [lintegral_enorm_fderiv_rpow_eq_ofReal hq (hu.1.of_le (by simp)) hu.2.1] at hle
  rw [qCapacity_def]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq
    (ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _))

/-! ### Translation invariance and dilation scaling -/

/-- Translation preserves capacity-admissibility. -/
theorem isQCapacityAdmissible_comp_add_right {E : Set ℂ} {u : ℂ → ℝ}
    (hu : IsQCapacityAdmissible E u) (a : ℂ) :
    IsQCapacityAdmissible ((a + ·) '' E) (fun z ↦ u (z + (-a))) := by
  refine ⟨hu.1.comp (contDiff_id.add contDiff_const),
    hu.2.1.comp_homeomorph (Homeomorph.addRight (-a)), ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  simpa [add_assoc] using hu.2.2 z hz

/-- Translation invariance of extended planar $q$-capacity. -/
theorem eQCapacity_image_add (q : ℝ) (a : ℂ) (E : Set ℂ) :
    eQCapacity q ((a + ·) '' E) = eQCapacity q E := by
  have le_one (v : ℂ) (B : Set ℂ) : eQCapacity q ((v + ·) '' B) ≤ eQCapacity q B :=
    le_eQCapacity fun u hu ↦ by
      have hfd : (fun z : ℂ ↦ ‖fderiv ℝ (fun w ↦ u (w + (-v))) z‖ₑ ^ q) =
          fun z : ℂ ↦ ‖fderiv ℝ u (z + (-v))‖ₑ ^ q := funext fun z ↦ by
        rw [fderiv_comp_add_right (-v)]
      exact (eQCapacity_le_of_isQCapacityAdmissible q
        (isQCapacityAdmissible_comp_add_right hu v)).trans_eq
        (by rw [hfd]; exact lintegral_add_right_eq_self (fun z ↦ ‖fderiv ℝ u z‖ₑ ^ q) (-v))
  refine le_antisymm (le_one a E) ?_
  have hback : ((-a) + ·) '' ((a + ·) '' E) = E := by ext z; simp [add_left_comm (-a) a z]
  simpa only [hback] using le_one (-a) ((a + ·) '' E)

/-- Translation invariance of real planar $q$-capacity. -/
theorem qCapacity_image_add (q : ℝ) (a : ℂ) (E : Set ℂ) :
    qCapacity q ((a + ·) '' E) = qCapacity q E := by
  rw [qCapacity_def, eQCapacity_image_add, qCapacity_def]

/-- Dilation preserves capacity-admissibility. -/
theorem isQCapacityAdmissible_comp_inv_smul {E : Set ℂ} {u : ℂ → ℝ}
    (hu : IsQCapacityAdmissible E u) {r : ℝ} (hr : r ≠ 0) :
    IsQCapacityAdmissible ((r • ·) '' E) (fun z ↦ u (r⁻¹ • z)) := by
  refine ⟨hu.1.comp (contDiff_const_smul r⁻¹), hu.2.1.comp_smul (inv_ne_zero hr), ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  simpa [smul_smul, hr] using hu.2.2 z hz

private lemma lintegral_enorm_fderiv_comp_inv_smul {q : ℝ} (hq : 0 < q) (u : ℂ → ℝ)
    {r : ℝ} (hr : 0 < r) :
    ∫⁻ z : ℂ, ‖fderiv ℝ (fun w ↦ u (r⁻¹ • w)) z‖ₑ ^ q ∂volume =
      ENNReal.ofReal (r ^ (2 - q)) * ∫⁻ z : ℂ, ‖fderiv ℝ u z‖ₑ ^ q ∂volume := by
  have h1 : (fun z : ℂ ↦ ‖fderiv ℝ (fun w ↦ u (r⁻¹ • w)) z‖ₑ ^ q) =
      fun z : ℂ ↦ ENNReal.ofReal ((r⁻¹) ^ q) * ‖fderiv ℝ u (r⁻¹ • z)‖ₑ ^ q := funext fun z ↦ by
    rw [fderiv_comp_smul (f := u) r⁻¹, eNorm_smul, Real.eNorm_eq_ofReal_abs,
      abs_of_pos (inv_pos.mpr hr), ENNReal.mul_rpow_of_nonneg _ _ hq.le,
      ENNReal.ofReal_rpow_of_nonneg (inv_pos.mpr hr).le hq.le]
  have hscale : (r⁻¹) ^ q * r ^ (2 : ℕ) = r ^ (2 - q) := by
    rw [Real.inv_rpow hr.le q, ← Real.rpow_natCast r 2, ← Real.rpow_neg hr.le, ← Real.rpow_add hr]
    ring_nf
  rw [h1, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    Measure.lintegral_comp_inv_smul volume (fun z ↦ ‖fderiv ℝ u z‖ₑ ^ q) hr.ne',
    Complex.finrank_real_complex, abs_of_pos (pow_pos hr 2), ← mul_assoc,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg (inv_pos.mpr hr).le q), hscale]

/-- Dilation scaling of extended planar $q$-capacity: for `q > 0` and `r > 0`,
`eQCapacity q ((r • ·) '' E) = ENNReal.ofReal (r ^ (2 - q)) * eQCapacity q E`. -/
theorem eQCapacity_image_smul {q r : ℝ} (hq : 0 < q) (hr : 0 < r) (E : Set ℂ) :
    eQCapacity q ((r • ·) '' E) = ENNReal.ofReal (r ^ (2 - q)) * eQCapacity q E := by
  have le_one {s : ℝ} (hs : 0 < s) (B : Set ℂ) :
      eQCapacity q ((s • ·) '' B) ≤ ENNReal.ofReal (s ^ (2 - q)) * eQCapacity q B := by
    have hs_pos : ENNReal.ofReal (s ^ (2 - q)) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hs _)).ne'
    have hdiv : (ENNReal.ofReal (s ^ (2 - q)))⁻¹ * eQCapacity q ((s • ·) '' B) ≤
        eQCapacity q B := le_eQCapacity fun u hu ↦ by
      have hle := eQCapacity_le_of_isQCapacityAdmissible q
        (isQCapacityAdmissible_comp_inv_smul hu hs.ne')
      rw [lintegral_enorm_fderiv_comp_inv_smul hq u hs] at hle
      exact (mul_le_mul_right hle _).trans_eq (by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hs_pos ENNReal.ofReal_ne_top, one_mul])
    exact (by rw [← mul_assoc, ENNReal.mul_inv_cancel hs_pos ENNReal.ofReal_ne_top, one_mul] :
      eQCapacity q ((s • ·) '' B) = _).trans_le (mul_le_mul_right hdiv _)
  refine le_antisymm (le_one hr E) ?_
  have hback : (r⁻¹ • ·) '' ((r • ·) '' E) = E := by
    ext z
    exact ⟨by rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩; simpa [hr.ne'] using hw,
      fun hz ↦ ⟨r • z, ⟨z, hz, rfl⟩, by simp [hr.ne']⟩⟩
  have hrev := le_one (inv_pos.mpr hr) ((r • ·) '' E)
  rw [hback] at hrev
  exact (mul_le_mul_right hrev (ENNReal.ofReal (r ^ (2 - q)))).trans_eq (by
    rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _),
      ← Real.mul_rpow hr.le (inv_pos.mpr hr).le, mul_inv_cancel₀ hr.ne',
      Real.one_rpow, ENNReal.ofReal_one, one_mul])

/-- Dilation scaling of real planar $q$-capacity on sets of finite capacity. -/
theorem qCapacity_image_smul {q r : ℝ} (hq : 0 < q) (hr : 0 < r) {E : Set ℂ}
    (hE : eQCapacity q E ≠ ⊤) :
    qCapacity q ((r • ·) '' E) = r ^ (2 - q) * qCapacity q E := by
  rw [qCapacity_def, qCapacity_def, eQCapacity_image_smul hq hr]
  conv_lhs =>
    rw [← ENNReal.ofReal_toReal hE, ← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _),
      ENNReal.toReal_ofReal (mul_nonneg (Real.rpow_nonneg hr.le _) ENNReal.toReal_nonneg)]

private lemma ball_eq_image_add_smul (a : ℂ) {r : ℝ} (hr : 0 < r) :
    ball a r = (a + ·) '' ((r • ·) '' ball (0 : ℂ) 1) := by
  ext z
  simp only [mem_ball, dist_eq_norm, mem_image]
  refine ⟨fun hz ↦ ?_, ?_⟩
  · refine ⟨z - a, ⟨r⁻¹ • (z - a), ?_, by simp [hr.ne']⟩, add_sub_cancel a z⟩
    simpa [norm_smul, abs_of_pos hr, inv_mul_lt_iff₀ hr] using hz
  · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    simpa [norm_smul, abs_of_pos hr] using mul_lt_mul_of_pos_left hw hr

private lemma closedBall_eq_image_add_smul (a : ℂ) {r : ℝ} (hr : 0 < r) :
    closedBall a r = (a + ·) '' ((r • ·) '' closedBall (0 : ℂ) 1) := by
  ext z
  simp only [mem_closedBall, dist_eq_norm, mem_image]
  refine ⟨fun hz ↦ ?_, ?_⟩
  · refine ⟨z - a, ⟨r⁻¹ • (z - a), ?_, by simp [hr.ne']⟩, add_sub_cancel a z⟩
    simpa [norm_smul, abs_of_pos hr, inv_mul_le_iff₀ hr] using hz
  · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    simpa [norm_smul, abs_of_pos hr] using mul_le_mul_of_nonneg_left hw hr.le

/-- **Ball scaling law for extended planar $q$-capacity.** -/
theorem eQCapacity_ball {q : ℝ} (hq : 0 < q) (a : ℂ) {r : ℝ} (hr : 0 < r) :
    eQCapacity q (ball a r) = ENNReal.ofReal (r ^ (2 - q)) * eQCapacity q (ball (0 : ℂ) 1) := by
  rw [ball_eq_image_add_smul a hr, eQCapacity_image_add, eQCapacity_image_smul hq hr]

/-- **Ball scaling law for real planar $q$-capacity**: for `q > 0`, `a : ℂ`, and `r > 0`,
`qCapacity q (ball a r) = r ^ (2 - q) * qCapacity q (ball 0 1)`. -/
theorem qCapacity_ball {q : ℝ} (hq : 0 < q) (a : ℂ) {r : ℝ} (hr : 0 < r) :
    qCapacity q (ball a r) = r ^ (2 - q) * qCapacity q (ball (0 : ℂ) 1) := by
  simp only [qCapacity_def, eQCapacity_ball hq a hr, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Real.rpow_nonneg hr.le _)]

/-- **Closed-ball scaling law for extended planar $q$-capacity.** -/
theorem eQCapacity_closedBall {q : ℝ} (hq : 0 < q) (a : ℂ) {r : ℝ} (hr : 0 < r) :
    eQCapacity q (closedBall a r) =
      ENNReal.ofReal (r ^ (2 - q)) * eQCapacity q (closedBall (0 : ℂ) 1) := by
  rw [closedBall_eq_image_add_smul a hr, eQCapacity_image_add, eQCapacity_image_smul hq hr]

/-- **Closed-ball scaling law for real planar $q$-capacity**: for `q > 0`, `a : ℂ`, and `r > 0`,
`qCapacity q (closedBall a r) = r ^ (2 - q) * qCapacity q (closedBall 0 1)`. -/
theorem qCapacity_closedBall {q : ℝ} (hq : 0 < q) (a : ℂ) {r : ℝ} (hr : 0 < r) :
    qCapacity q (closedBall a r) = r ^ (2 - q) * qCapacity q (closedBall (0 : ℂ) 1) := by
  simp only [qCapacity_def, eQCapacity_closedBall hq a hr, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Real.rpow_nonneg hr.le _)]

/-- For `q > 0`, the extended planar $q$-capacity of any bounded set is finite. -/
theorem eQCapacity_lt_top_of_isBounded {q : ℝ} (hq : 0 < q) {E : Set ℂ}
    (hE : Bornology.IsBounded E) : eQCapacity q E < ⊤ := by
  obtain ⟨u, hu⟩ := exists_isQCapacityAdmissible_of_isBounded hE
  refine (eQCapacity_le_of_isQCapacityAdmissible q hu).trans_lt ?_
  rw [lintegral_enorm_fderiv_rpow_eq_ofReal hq (hu.1.of_le (by simp)) hu.2.1]
  exact ENNReal.ofReal_lt_top

/-- For `q > 0`, a subset `E ⊆ ℂ` has finite extended planar $q$-capacity if and only if `E` is
bounded. -/
theorem eQCapacity_lt_top_iff_isBounded {q : ℝ} (hq : 0 < q) (E : Set ℂ) :
    eQCapacity q E < ⊤ ↔ Bornology.IsBounded E := by
  refine ⟨fun hlt ↦ ?_, eQCapacity_lt_top_of_isBounded hq⟩
  have hex : ∃ u : ℂ → ℝ, IsQCapacityAdmissible E u := by
    by_contra hnone
    push Not at hnone
    exact hlt.not_ge (le_eQCapacity fun u hu ↦ absurd hu (hnone u))
  obtain ⟨u, hu⟩ := hex
  refine hu.2.1.isCompact.isBounded.subset fun z hz ↦ subset_tsupport u ?_
  rw [Function.mem_support, hu.2.2 z hz]
  exact one_ne_zero

/-- For `q > 0`, the extended planar $q$-capacity of any ball is finite. -/
theorem eQCapacity_ball_lt_top {q : ℝ} (hq : 0 < q) (a : ℂ) (r : ℝ) :
    eQCapacity q (ball a r) < ⊤ :=
  eQCapacity_lt_top_of_isBounded hq (isBounded_ball (x := a) (r := r))

/-- For `q > 0`, the extended planar $q$-capacity of any closed ball is finite. -/
theorem eQCapacity_closedBall_lt_top {q : ℝ} (hq : 0 < q) (a : ℂ) (r : ℝ) :
    eQCapacity q (closedBall a r) < ⊤ :=
  eQCapacity_lt_top_of_isBounded hq (isBounded_closedBall (x := a) (r := r))

/-! ### Planar Gagliardo–Nirenberg–Sobolev inequality -/

private lemma planar_pstar_props {q : ℝ} (hq1 : 1 ≤ q) (hq2 : q < 2) :
    let p := ENNReal.ofReal q
    let pstar := ENNReal.ofReal (2 * q / (2 - q))
    (1 : ℝ≥0∞) ≤ p ∧ pstar ≠ ⊤ ∧ pstar ≠ 0 ∧
      pstar⁻¹ + (finrank ℝ ℂ : ℝ≥0∞)⁻¹ = p⁻¹ := by
  intro p pstar
  have hden : 0 < 2 - q := sub_pos.mpr hq2
  have hq0 : 0 < q := zero_lt_one.trans_le hq1
  have hpstar_pos : 0 < 2 * q / (2 - q) := by positivity
  refine ⟨by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hq1,
    ENNReal.ofReal_ne_top, (ENNReal.ofReal_pos.mpr hpstar_pos).ne', ?_⟩
  have hreal_inv : (2 * q / (2 - q))⁻¹ + (2 : ℝ)⁻¹ = q⁻¹ := by
    field_simp [hden.ne', hq0.ne']
    ring
  rw [Complex.finrank_real_complex, ← ENNReal.ofReal_inv_of_pos hpstar_pos,
    show ((2 : ℕ) : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
    ← ENNReal.ofReal_inv_of_pos two_pos, ← ENNReal.ofReal_add (by positivity) (by positivity),
    hreal_inv, ENNReal.ofReal_inv_of_pos hq0]

/-- **Planar Gagliardo–Nirenberg–Sobolev inequality** in `Lᵖ` form for `u ∈ C_c¹(ℂ, ℝ)` and
`1 ≤ q < 2`. -/
theorem planar_sobolev_eLpNorm_le {q : ℝ} (hq1 : 1 ≤ q) (hq2 : q < 2) {u : ℂ → ℝ}
    (hu : ContDiff ℝ 1 u) (hus : HasCompactSupport u) :
    eLpNorm u (ENNReal.ofReal (2 * q / (2 - q))) volume ≤
      (SNormLESNormFDerivOfEqConst ℝ (volume : Measure ℂ) q : ℝ≥0∞) *
        eLpNorm (fderiv ℝ u) (ENNReal.ofReal q) volume := by
  obtain ⟨hp1, hpstar_top, -, hexp⟩ := planar_pstar_props hq1 hq2
  have : Fact (1 ≤ ENNReal.ofReal q) := ⟨hp1⟩
  obtain ⟨w, hwv, -, -, hgrad_norm⟩ :=
    TauCeti.W1p.exists_value_gradient_ae_eq_of_hasCompactSupport
      (mu := (volume : Measure ℂ)) (p := ENNReal.ofReal q) hu hus
  have hgrad_eLp : eLpNorm (∇ u) (ENNReal.ofReal q) volume =
      eLpNorm (fderiv ℝ u) (ENNReal.ofReal q) volume :=
    eLpNorm_congr_norm_ae
      ((InnerProductSpace.toDual ℝ ℂ).symm.continuous.comp
        (hu.continuous_fderiv one_ne_zero)).aestronglyMeasurable
      (hu.continuous_fderiv one_ne_zero).aestronglyMeasurable
      (.of_forall fun _ ↦ LinearIsometryEquiv.norm_map _ _)
  have hgrad_lt : eLpNorm (∇ u) (ENNReal.ofReal q) volume < ⊤ := by
    rw [hgrad_eLp]
    exact ((hu.continuous_fderiv one_ne_zero).memLp_of_hasCompactSupport
      (hus.fderiv ℝ)).eLpNorm_lt_top
  have hgrad_eq : ENNReal.ofReal ‖TauCeti.W1p.gradient w‖ =
      eLpNorm (fderiv ℝ u) (ENNReal.ofReal q) volume := by
    rw [hgrad_norm, ENNReal.ofReal_toReal hgrad_lt.ne, hgrad_eLp]
  calc eLpNorm u (ENNReal.ofReal (2 * q / (2 - q))) volume
      = ENNReal.ofReal ‖TauCeti.W1p.sobolevEmbeddingTopL hpstar_top hexp w‖ := by
        rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_lt_top _).ne,
          eLpNorm_congr_ae (TauCeti.W1p.coeFn_sobolevEmbeddingTopL hpstar_top hexp w)]
        conv_rhs =>
          rw [eLpNorm_congr_ae (by simpa only [Opens.coe_top, Measure.restrict_univ] using hwv),
            Opens.coe_top, Measure.restrict_univ]
    _ ≤ ENNReal.ofReal (SNormLESNormFDerivOfEqConst ℝ (volume : Measure ℂ) q *
          ‖TauCeti.W1p.gradient w‖) :=
        ENNReal.ofReal_le_ofReal (by
          simpa only [ENNReal.toReal_ofReal (zero_le_one.trans hq1)] using
            TauCeti.W1p.norm_sobolevEmbeddingTopL_le hpstar_top hexp w)
    _ = (SNormLESNormFDerivOfEqConst ℝ (volume : Measure ℂ) q : ℝ≥0∞) *
          eLpNorm (fderiv ℝ u) (ENNReal.ofReal q) volume := by
        rw [ENNReal.ofReal_mul (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal, hgrad_eq]

/-- **Planar Gagliardo–Nirenberg–Sobolev inequality** in integral form for `u ∈ C_c¹(ℂ, ℝ)` and
`1 ≤ q < 2`. -/
theorem integral_rpow_sobolev_le_of_contDiff_hasCompactSupport {q : ℝ} (hq1 : 1 ≤ q) (hq2 : q < 2)
    {u : ℂ → ℝ} (hu : ContDiff ℝ 1 u) (hus : HasCompactSupport u) :
    (∫ z : ℂ, |u z| ^ (2 * q / (2 - q)) ∂volume) ^ ((2 - q) / 2) ≤
      (SNormLESNormFDerivOfEqConst ℝ (volume : Measure ℂ) q : ℝ) ^ q *
        ∫ z : ℂ, ‖fderiv ℝ u z‖ ^ q ∂volume := by
  have hden : 0 < 2 - q := sub_pos.mpr hq2
  have hq0 : 0 < q := zero_lt_one.trans_le hq1
  have hpstar_pos : 0 < 2 * q / (2 - q) := by positivity
  let pstar : ℝ := 2 * q / (2 - q)
  have hu_int : Integrable (fun z : ℂ ↦ |u z| ^ pstar) volume :=
    (hu.continuous.abs.rpow_const fun _ ↦ Or.inr hpstar_pos.le).integrable_of_hasCompactSupport
      (hus.abs.comp_left (g := (· ^ pstar)) (Real.zero_rpow hpstar_pos.ne'))
  have hu_eLp : eLpNorm u (ENNReal.ofReal pstar) volume =
      ENNReal.ofReal ((∫ z : ℂ, |u z| ^ pstar ∂volume) ^ (1 / pstar)) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hpstar_pos).ne'
        ENNReal.ofReal_ne_top hu.continuous.aestronglyMeasurable,
      ENNReal.toReal_ofReal hpstar_pos.le]
    have hfun : (fun z : ℂ ↦ ‖u z‖ₑ ^ pstar) = fun z : ℂ ↦ ENNReal.ofReal (|u z| ^ pstar) :=
      funext fun z ↦ by
        rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hpstar_pos.le]
    rw [hfun, ← ofReal_integral_eq_lintegral_ofReal hu_int
        (.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
      ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
        (by positivity)]
  have hdu_eLp : eLpNorm (fderiv ℝ u) (ENNReal.ofReal q) volume =
      ENNReal.ofReal ((∫ z : ℂ, ‖fderiv ℝ u z‖ ^ q ∂volume) ^ (1 / q)) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hq0).ne'
        ENNReal.ofReal_ne_top (hu.continuous_fderiv one_ne_zero).aestronglyMeasurable,
      ENNReal.toReal_ofReal hq0.le, lintegral_enorm_fderiv_rpow_eq_ofReal hq0 hu hus,
      ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
        (by positivity)]
  have hle := planar_sobolev_eLpNorm_le hq1 hq2 hu hus
  change eLpNorm u (ENNReal.ofReal pstar) volume ≤ _ at hle
  rw [hu_eLp, hdu_eLp, ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_mul (NNReal.coe_nonneg _)] at hle
  have hreal : (∫ z : ℂ, |u z| ^ pstar ∂volume) ^ (1 / pstar) ≤
      (SNormLESNormFDerivOfEqConst ℝ (volume : Measure ℂ) q : ℝ) *
        (∫ z : ℂ, ‖fderiv ℝ u z‖ ^ q ∂volume) ^ (1 / q) :=
    (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (NNReal.coe_nonneg _)
      (Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _))).mp hle
  have hpow := Real.rpow_le_rpow
    (Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _) hreal hq0.le
  rw [← Real.rpow_mul (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
    Real.mul_rpow (NNReal.coe_nonneg _)
      (Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _),
    ← Real.rpow_mul (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
    one_div_mul_cancel hq0.ne', Real.rpow_one] at hpow
  have hexp_eq : (1 / pstar) * q = (2 - q) / 2 := by
    dsimp [pstar]
    field_simp [hden.ne', hq0.ne']
  simpa only [hexp_eq] using hpow

/-! ### Positivity, infiniteness, and concrete witnesses -/

private lemma pi_rpow_le_sobolev_integral {q : ℝ} (hq1 : 1 ≤ q) (hq2 : q < 2) {u : ℂ → ℝ}
    (hu : IsQCapacityAdmissible (ball (0 : ℂ) 1) u) :
    Real.pi ^ ((2 - q) / 2) ≤
      (SNormLESNormFDerivOfEqConst ℝ (volume : Measure ℂ) q : ℝ) ^ q *
        ∫ z : ℂ, ‖fderiv ℝ u z‖ ^ q ∂volume := by
  let pstar : ℝ := 2 * q / (2 - q)
  have hpstar_pos : 0 < pstar := by positivity
  have hu_int : Integrable (fun z : ℂ ↦ |u z| ^ pstar) volume :=
    (hu.1.continuous.abs.rpow_const fun _ ↦ Or.inr hpstar_pos.le).integrable_of_hasCompactSupport
      (hu.2.1.abs.comp_left (g := (· ^ pstar)) (Real.zero_rpow hpstar_pos.ne'))
  have hball_vol : (∫ _ in ball (0 : ℂ) 1, (1 : ℝ) ∂volume) = Real.pi := by
    rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real_def, Complex.volume_ball,
      ENNReal.ofReal_one, one_pow, one_mul, ENNReal.coe_toReal, NNReal.coe_real_pi]
  have hpi_le : Real.pi ≤ ∫ z : ℂ, |u z| ^ pstar ∂volume :=
    calc Real.pi = ∫ _ in ball (0 : ℂ) 1, (1 : ℝ) ∂volume := hball_vol.symm
      _ = ∫ z in ball (0 : ℂ) 1, |u z| ^ pstar ∂volume :=
        setIntegral_congr_fun measurableSet_ball fun z hz ↦ by
          rw [hu.2.2 z hz, abs_one, Real.one_rpow]
      _ ≤ ∫ z : ℂ, |u z| ^ pstar ∂volume :=
        setIntegral_le_integral hu_int (.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
  exact (Real.rpow_le_rpow Real.pi_pos.le hpi_le (by positivity)).trans
    (integral_rpow_sobolev_le_of_contDiff_hasCompactSupport hq1 hq2 (hu.1.of_le (by simp)) hu.2.1)

private lemma snormLESNormFDerivOfEqConst_complex_pos {q : ℝ} (hq1 : 1 ≤ q) (hq2 : q < 2) :
    0 < (SNormLESNormFDerivOfEqConst ℝ (volume : Measure ℂ) q : ℝ) := by
  have hq0 : 0 < q := zero_lt_one.trans_le hq1
  let χ : ContDiffBump (0 : ℂ) := ⟨1, 2, one_pos, one_lt_two⟩
  have hχ : IsQCapacityAdmissible (ball (0 : ℂ) 1) χ :=
    isQCapacityAdmissible_mono ball_subset_closedBall (isQCapacityAdmissible_contDiffBump χ)
  have hle := pi_rpow_le_sobolev_integral hq1 hq2 hχ
  have hpos : 0 < Real.pi ^ ((2 - q) / 2) := Real.rpow_pos_of_pos Real.pi_pos _
  rcases (NNReal.coe_nonneg _).eq_or_lt with h0 | hposC
  · rw [← h0, Real.zero_rpow hq0.ne', zero_mul] at hle
    exact False.elim (hpos.not_ge hle)
  · exact hposC

/-- Explicit planar Sobolev lower bound on the unit-disk $q$-capacity for `1 ≤ q < 2`:
`π ^ ((2 - q) / 2) / C ^ q ≤ qCapacity q (ball 0 1)`, where
`C = SNormLESNormFDerivOfEqConst ℝ (volume : Measure ℂ) q`. -/
theorem le_qCapacity_ball_unit {q : ℝ} (hq1 : 1 ≤ q) (hq2 : q < 2) :
    Real.pi ^ ((2 - q) / 2) /
        (SNormLESNormFDerivOfEqConst ℝ (volume : Measure ℂ) q : ℝ) ^ q ≤
      qCapacity q (ball (0 : ℂ) 1) := by
  have hq0 : 0 < q := zero_lt_one.trans_le hq1
  have hC_pos : 0 < (SNormLESNormFDerivOfEqConst ℝ (volume : Measure ℂ) q : ℝ) ^ q :=
    Real.rpow_pos_of_pos (snormLESNormFDerivOfEqConst_complex_pos hq1 hq2) _
  have he_le :
      ENNReal.ofReal (Real.pi ^ ((2 - q) / 2) /
          (SNormLESNormFDerivOfEqConst ℝ (volume : Measure ℂ) q : ℝ) ^ q) ≤
        eQCapacity q (ball (0 : ℂ) 1) := by
    refine le_eQCapacity fun u hu ↦ ?_
    have hreal : Real.pi ^ ((2 - q) / 2) /
          (SNormLESNormFDerivOfEqConst ℝ (volume : Measure ℂ) q : ℝ) ^ q ≤
        ∫ z : ℂ, ‖fderiv ℝ u z‖ ^ q ∂volume :=
      (div_le_iff₀' hC_pos).mpr (pi_rpow_le_sobolev_integral hq1 hq2 hu)
    rw [lintegral_enorm_fderiv_rpow_eq_ofReal hq0 (hu.1.of_le (by simp)) hu.2.1]
    exact ENNReal.ofReal_le_ofReal hreal
  rw [qCapacity_def]
  exact (ENNReal.toReal_ofReal (by positivity)).symm.trans_le
    (ENNReal.toReal_mono (eQCapacity_ball_lt_top hq0 0 1).ne he_le)

/-- **Strict positivity of planar $q$-capacity of the unit ball** for `1 ≤ q < 2`. -/
theorem qCapacity_ball_pos {q : ℝ} (hq1 : 1 ≤ q) (hq2 : q < 2) :
    0 < qCapacity q (ball (0 : ℂ) 1) := by
  have hC := snormLESNormFDerivOfEqConst_complex_pos hq1 hq2
  exact (div_pos (Real.rpow_pos_of_pos Real.pi_pos _) (Real.rpow_pos_of_pos hC _)).trans_le
    (le_qCapacity_ball_unit hq1 hq2)

/-- For `1 ≤ q < 2`, every singleton has extended planar $q$-capacity `0`. -/
theorem eQCapacity_singleton {q : ℝ} (hq1 : 1 ≤ q) (hq2 : q < 2) (a : ℂ) :
    eQCapacity q ({a} : Set ℂ) = 0 := by
  have hq0 : 0 < q := zero_lt_one.trans_le hq1
  have hden : 0 < 2 - q := sub_pos.mpr hq2
  have hle_ball : eQCapacity q ({a} : Set ℂ) ≤ eQCapacity q (ball a 1) :=
    eQCapacity_mono q (singleton_subset_iff.mpr (mem_ball_self one_pos))
  have hfin : eQCapacity q ({a} : Set ℂ) < ⊤ :=
    hle_ball.trans_lt (eQCapacity_ball_lt_top hq0 a 1)
  have hreal_le : ∀ r : ℝ, r ∈ Ioi (0 : ℝ) →
      qCapacity q ({a} : Set ℂ) ≤ r ^ (2 - q) * qCapacity q (ball (0 : ℂ) 1) := fun r hr ↦ by
    have hsub : ({a} : Set ℂ) ⊆ ball a r := singleton_subset_iff.mpr (mem_ball_self hr)
    exact (qCapacity_mono hsub (eQCapacity_ball_lt_top hq0 a r).ne).trans_eq
      (qCapacity_ball hq0 a hr)
  have hlim : Tendsto (fun r : ℝ ↦ r ^ (2 - q) * qCapacity q (ball (0 : ℂ) 1))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h0 : Tendsto (fun r : ℝ ↦ r ^ (2 - q)) (𝓝[>] (0 : ℝ)) (𝓝 ((0 : ℝ) ^ (2 - q))) :=
      (Real.continuousAt_rpow_const 0 (2 - q) (Or.inr hden.le)).tendsto.mono_left
        nhdsWithin_le_nhds
    rw [Real.zero_rpow hden.ne'] at h0
    simpa only [zero_mul] using h0.mul_const (qCapacity q (ball (0 : ℂ) 1))
  have hreal_le0 : qCapacity q ({a} : Set ℂ) ≤ 0 :=
    le_of_tendsto_of_tendsto tendsto_const_nhds hlim
      (eventually_mem_nhdsWithin.mono fun r hr ↦ hreal_le r hr)
  have hreal_eq0 : qCapacity q ({a} : Set ℂ) = 0 :=
    le_antisymm hreal_le0 (qCapacity_nonneg q {a})
  rw [qCapacity_def, ENNReal.toReal_eq_zero_iff] at hreal_eq0
  exact hreal_eq0.resolve_right hfin.ne

/-- For `1 ≤ q < 2`, every singleton has real planar $q$-capacity `0`. -/
theorem qCapacity_singleton {q : ℝ} (hq1 : 1 ≤ q) (hq2 : q < 2) (a : ℂ) :
    qCapacity q ({a} : Set ℂ) = 0 := by
  rw [qCapacity_def, eQCapacity_singleton hq1 hq2 a, ENNReal.toReal_zero]

/-- For `q > 2`, every planar ball has extended $q$-capacity `0`. -/
theorem eQCapacity_ball_eq_zero_of_two_lt {q : ℝ} (hq : 2 < q) (a : ℂ) (r : ℝ) :
    eQCapacity q (ball a r) = 0 := by
  have hq0 : 0 < q := zero_lt_two.trans hq
  rcases le_or_gt r 0 with hr | hr
  · rw [ball_eq_empty.mpr hr, eQCapacity_empty hq0]
  · have hunit : eQCapacity q (ball (0 : ℂ) 1) = 0 := by
      have hfin : eQCapacity q (ball (0 : ℂ) 1) < ⊤ := eQCapacity_ball_lt_top hq0 0 1
      have hreal_le : qCapacity q (ball (0 : ℂ) 1) ≤
          (2 : ℝ) ^ (2 - q) * qCapacity q (ball (0 : ℂ) 1) := by
        simpa only [qCapacity_ball hq0 0 two_pos] using
          qCapacity_mono (ball_subset_ball (by norm_num : (1 : ℝ) ≤ 2))
            (eQCapacity_ball_lt_top hq0 0 2).ne
      have hpow_lt : (2 : ℝ) ^ (2 - q) < 1 :=
        Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (sub_neg.mpr hq)
      have hreal_eq0 : qCapacity q (ball (0 : ℂ) 1) = 0 := by
        nlinarith [qCapacity_nonneg q (ball (0 : ℂ) 1)]
      rw [qCapacity_def, ENNReal.toReal_eq_zero_iff] at hreal_eq0
      exact hreal_eq0.resolve_right hfin.ne
    rw [eQCapacity_ball hq0 a hr, hunit, mul_zero]

/-- The extended planar $q$-capacity of the entire complex plane is `⊤`. -/
theorem eQCapacity_univ_eq_top (q : ℝ) : eQCapacity q (univ : Set ℂ) = ⊤ := by
  refine eq_top_iff.mpr (le_eQCapacity fun u hu ↦ ?_)
  exfalso
  have hsupp : tsupport u = (univ : Set ℂ) := by
    have hs : Function.support u = (univ : Set ℂ) :=
      eq_univ_iff_forall.mpr fun z ↦ Function.mem_support.mpr <| by
        rw [hu.2.2 z (mem_univ z)]; exact one_ne_zero
    rw [tsupport, hs, closure_univ]
  have hcpt : IsCompact (univ : Set ℂ) := hsupp ▸ hu.2.1
  exact hcpt.measure_lt_top.ne (measure_univ_of_isAddLeftInvariant (volume : Measure ℂ))

/-- Concrete positive witness: the unit disk has strictly positive `(3 / 2)`-capacity. -/
theorem qCapacity_ball_three_halves_pos : 0 < qCapacity (3 / 2) (ball (0 : ℂ) 1) :=
  qCapacity_ball_pos (by norm_num) (by norm_num)

/- Concrete positive witness: the standard smooth bump on `ℂ` is admissible for `ball 0 1`. -/
example :
    IsQCapacityAdmissible (ball (0 : ℂ) 1)
      ((⟨1, 2, one_pos, one_lt_two⟩ : ContDiffBump (0 : ℂ)) : ℂ → ℝ) :=
  isQCapacityAdmissible_mono ball_subset_closedBall
    (isQCapacityAdmissible_contDiffBump ⟨1, 2, one_pos, one_lt_two⟩)

/-- Concrete negative witness: the constant function `1` is not capacity-admissible because it
lacks compact support on `ℂ`. -/
theorem not_isQCapacityAdmissible_const_one {E : Set ℂ} :
    ¬ IsQCapacityAdmissible E (fun _ : ℂ ↦ (1 : ℝ)) := by
  rintro ⟨-, hsupp, -⟩
  have hts : tsupport (fun _ : ℂ ↦ (1 : ℝ)) = (univ : Set ℂ) := by
    rw [tsupport, Function.support_const one_ne_zero, closure_univ]
  have hcpt : IsCompact (univ : Set ℂ) := hts ▸ hsupp
  exact hcpt.measure_lt_top.ne (measure_univ_of_isAddLeftInvariant (volume : Measure ℂ))

end PaperLib.Complex
