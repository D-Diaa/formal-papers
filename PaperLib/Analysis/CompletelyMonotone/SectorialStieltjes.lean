module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import TauCeti.Analysis.CompletelyMonotone.Stieltjes.Holomorphic

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.Analysis.CompletelyMonotone.Stieltjes.Pick
import TauCeti.Analysis.CompletelyMonotone.Stieltjes.Uniqueness
import TauCeti.Analysis.Complex.SlitPlane
import TauCeti.MeasureTheory.Integral.Bochner.Basic

/-!
# Complex Herglotz–Nevanlinna Stieltjes Transforms and Sectorial Pick Subclasses

Herglotz–Nevanlinna functions on `ℂ \ ℝ`, the Kac–Krein complex Stieltjes class `S` on `ℂ \ [0, ∞)`
with representation and uniqueness, the unbounded-variation subclass `S₀(R)`, and the sectorial
Pick subclasses `S^β` and `S^{β₁, β₂}` with sharp minimal-angle theorems.

## Main declarations

* `TauCeti.IsHerglotzNevanlinna`: cone closure, positivity dichotomy, negative reciprocal, Möbius.
* `TauCeti.extNonnegReals`, `TauCeti.IsKacKreinStieltjes`, `TauCeti.RepresentsKacKreinStieltjes`:
  bridge to `TauCeti.stieltjesExtension`, representation & uniqueness, negative-axis monotonicity.
* `TauCeti.IsUnboundedStieltjes`: strict imaginary positivity and vertical asymptotic criterion.
* `TauCeti.sectorialPickKernel`, `TauCeti.IsSectorialStieltjes`,
  `TauCeti.IsBoundarySectorialStieltjes`: monotonicity, exact quadratic identity, boundary measure
  characterization, sharp inclusion `S^{β₁, β₂} ⊆ S^{β₂}`, converse `β₂ ≤ β`, arctan corollary.
* Witnesses: `z ↦ (1 - z)⁻¹` and the power-law density `t ↦ t^(-1/4)` on `[1, ∞)`.
-/

public section
noncomputable section
open Complex Filter MeasureTheory Set Topology
open scoped BigOperators ComplexConjugate ENNReal NNReal

namespace TauCeti

/-! ### Section 1: Herglotz–Nevanlinna Functions -/

/-- A function $V \colon \mathbb{C} \to \mathbb{C}$ is *Herglotz–Nevanlinna* if it is holomorphic
on $\mathbb{C} \setminus \mathbb{R}$, commutes with conjugation, and maps $\mathbb{C}_+$ into
$\overline{\mathbb{C}_+}$. -/
def IsHerglotzNevanlinna (V : ℂ → ℂ) : Prop :=
  AnalyticOnNhd ℂ V {z : ℂ | z.im ≠ 0} ∧ (∀ z : ℂ, z.im ≠ 0 → V (conj z) = conj (V z)) ∧
    (∀ z : ℂ, 0 < z.im → 0 ≤ (V z).im)

theorem isHerglotzNevanlinna_def (V : ℂ → ℂ) : IsHerglotzNevanlinna V =
    (AnalyticOnNhd ℂ V {z : ℂ | z.im ≠ 0} ∧ (∀ z : ℂ, z.im ≠ 0 → V (conj z) = conj (V z)) ∧
      (∀ z : ℂ, 0 < z.im → 0 ≤ (V z).im)) := by rfl

@[simp, grind =] theorem isHerglotzNevanlinna_iff {V : ℂ → ℂ} : IsHerglotzNevanlinna V ↔
    AnalyticOnNhd ℂ V {z : ℂ | z.im ≠ 0} ∧ (∀ z : ℂ, z.im ≠ 0 → V (conj z) = conj (V z)) ∧
      (∀ z : ℂ, 0 < z.im → 0 ≤ (V z).im) := Iff.rfl

namespace IsHerglotzNevanlinna
variable {V W : ℂ → ℂ}

lemma analyticOnNhd (hV : IsHerglotzNevanlinna V) : AnalyticOnNhd ℂ V {z : ℂ | z.im ≠ 0} := hV.1

lemma map_conj (hV : IsHerglotzNevanlinna V) {z : ℂ} (hz : z.im ≠ 0) :
    V (conj z) = conj (V z) := hV.2.1 z hz

lemma im_nonneg (hV : IsHerglotzNevanlinna V) {z : ℂ} (hz : 0 < z.im) : 0 ≤ (V z).im := hV.2.2 z hz

lemma im_nonpos (hV : IsHerglotzNevanlinna V) {z : ℂ} (hz : z.im < 0) : (V z).im ≤ 0 := by
  have h2 := hV.im_nonneg (show 0 < (conj z).im by simp [hz])
  rw [hV.map_conj hz.ne, conj_im] at h2; linarith

lemma im_mul_im_nonneg (hV : IsHerglotzNevanlinna V) {z : ℂ} (hz : z.im ≠ 0) :
    0 ≤ z.im * (V z).im :=
  (lt_or_gt_of_ne hz).elim (fun h ↦ mul_nonneg_of_nonpos_of_nonpos h.le (hV.im_nonpos h))
    fun h ↦ mul_nonneg h.le (hV.im_nonneg h)

/-- Herglotz–Nevanlinna functions are closed under pointwise addition. -/
theorem add (hV : IsHerglotzNevanlinna V) (hW : IsHerglotzNevanlinna W) :
    IsHerglotzNevanlinna (V + W) :=
  ⟨hV.analyticOnNhd.add hW.analyticOnNhd, fun z hz ↦ by simp [hV.map_conj hz, hW.map_conj hz],
    fun z hz ↦ by simp [add_nonneg (hV.im_nonneg hz) (hW.im_nonneg hz)]⟩

/-- Herglotz–Nevanlinna functions are closed under nonnegative real scaling. -/
theorem smul (hV : IsHerglotzNevanlinna V) {c : ℝ} (hc : 0 ≤ c) :
    IsHerglotzNevanlinna (fun z ↦ (c : ℂ) * V z) :=
  ⟨analyticOnNhd_const.mul hV.analyticOnNhd, fun z hz ↦ by simp [hV.map_conj hz],
    fun z hz ↦ by rw [im_ofReal_mul]; exact mul_nonneg hc (hV.im_nonneg hz)⟩

/-- **Strict positivity dichotomy.** Either `Im (V z) > 0` on `ℂ_+`, or `V` is a real constant. -/
theorem forall_im_pos_or_exists_const (hV : IsHerglotzNevanlinna V) :
    (∀ z : ℂ, 0 < z.im → 0 < (V z).im) ∨ (∃ c : ℝ, ∀ z : ℂ, z.im ≠ 0 → V z = (c : ℂ)) := by
  obtain ⟨ρ, b, hρfin, hb, hrep⟩ := exists_isFiniteMeasure_eq_nevanlinnaKernel_add
    (hV.analyticOnNhd.mono fun z hz ↦ ne_of_gt hz).differentiableOn fun z hz ↦ hV.im_nonneg hz
  let _ : IsFiniteMeasure ρ := hρfin
  by_cases hzero : b = 0 ∧ ρ = 0
  · obtain ⟨rfl, rfl⟩ := hzero; refine Or.inr ⟨(V I).re, fun z hz ↦ (lt_or_gt_of_ne hz).elim
      (fun hlt ↦ ?_) fun hgt ↦ by simpa using hrep z hgt⟩
    have h1 := hrep (conj z) (by simp [hlt]); rw [hV.map_conj hz] at h1
    simpa using congrArg (starRingEnd ℂ) h1
  · refine Or.inl fun z hz ↦ ?_
    have hpk (x : ℝ) : 0 < (nevanlinnaKernel z x).im := (nevanlinnaKernel_im z x).symm ▸ div_pos
      (mul_pos hz (by positivity))
      (normSq_pos.mpr fun h0 ↦ hz.ne' (by simpa [sub_im] using congrArg Complex.im h0))
    rw [hrep z hz, add_im, add_im, im_ofReal_mul, ofReal_im, add_zero,
      show (∫ x : ℝ, nevanlinnaKernel z x ∂ρ).im = ∫ x : ℝ, (nevanlinnaKernel z x).im ∂ρ by
        simpa [RCLike.im_to_complex] using (integral_im (integrable_nevanlinnaKernel hz ρ)).symm]
    by_cases hb0 : b = 0
    · rw [hb0, zero_mul, zero_add]; exact lt_of_not_ge fun hle ↦ hzero ⟨hb0,
        MeasureTheory.measure_eq_zero_of_integral_eq_zero_of_ae_pos (.of_forall hpk)
          (integrable_nevanlinnaKernel hz ρ).im (le_antisymm hle (integral_nonneg fun _ ↦
            (hpk _).le))⟩
    · linarith [mul_pos (hb.lt_of_ne' hb0) hz, integral_nonneg (μ := ρ) fun x ↦ (hpk x).le]

/-- Negative reciprocal `z ↦ -(V z)⁻¹` of a non-vanishing Herglotz–Nevanlinna function. -/
theorem neg_inv (hV : IsHerglotzNevanlinna V) (hne : ∀ z : ℂ, 0 < z.im → V z ≠ 0) :
    IsHerglotzNevanlinna (fun z ↦ -(V z)⁻¹) :=
  ⟨(hV.analyticOnNhd.inv fun z hz ↦ (lt_or_gt_of_ne hz).elim
      (fun hlt h0 ↦ hne (conj z) (by simp [hlt]) (by rw [hV.map_conj hz, h0, map_zero]))
      (hne z)).neg, fun z hz ↦ by simp [hV.map_conj hz], fun z hz ↦ by
    simpa [neg_div] using div_nonneg (hV.im_nonneg hz) (normSq_nonneg (V z))⟩

/-- Positive-determinant real Möbius transformations preserve strict Herglotz–Nevanlinna maps. -/
theorem mobius (hV : IsHerglotzNevanlinna V) (hpos : ∀ z : ℂ, 0 < z.im → 0 < (V z).im)
    {a b c d : ℝ} (hdet : 0 < a * d - b * c) :
    IsHerglotzNevanlinna (fun z ↦ ((a : ℂ) * V z + (b : ℂ)) / ((c : ℂ) * V z + (d : ℂ))) := by
  have hden : ∀ z ∈ {z : ℂ | z.im ≠ 0}, (c : ℂ) * V z + (d : ℂ) ≠ 0 := fun z hz h0 ↦ by
    have hVim : (V z).im ≠ 0 := (lt_or_gt_of_ne hz).elim (fun hlt ↦ by
      have h1 := hpos (conj z) (by simp [hlt]); rw [hV.map_conj hz, conj_im] at h1; linarith)
      fun hgt ↦ (hpos z hgt).ne'
    have hc0 : c = 0 := (mul_eq_zero.mp (by simpa using congrArg Complex.im h0)).resolve_right hVim
    have hd0 : d = 0 := by simpa [hc0] using congrArg Complex.re h0
    subst hc0 hd0; linarith
  refine ⟨((analyticOnNhd_const.mul hV.analyticOnNhd).add analyticOnNhd_const).div
      ((analyticOnNhd_const.mul hV.analyticOnNhd).add analyticOnNhd_const) hden,
    fun z hz ↦ by simp [hV.map_conj hz], fun z hz ↦ ?_⟩
  rw [div_im]; simp only [add_re, add_im, re_ofReal_mul, im_ofReal_mul, ofReal_re, ofReal_im,
    add_zero, ← sub_div, show a * (V z).im * (c * (V z).re + d) - (a * (V z).re + b) *
      (c * (V z).im) = (a * d - b * c) * (V z).im by ring]
  exact div_nonneg (mul_nonneg hdet.le (hpos z hz).le) (normSq_nonneg _)
end IsHerglotzNevanlinna

/-- Real constants are Herglotz–Nevanlinna functions. -/
theorem isHerglotzNevanlinna_const (c : ℝ) : IsHerglotzNevanlinna (fun _ : ℂ ↦ (c : ℂ)) :=
  ⟨analyticOnNhd_const, fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩

/-- The identity `z ↦ z` is a Herglotz–Nevanlinna function. -/
theorem isHerglotzNevanlinna_id : IsHerglotzNevanlinna (fun z : ℂ ↦ z) :=
  ⟨analyticOnNhd_id, fun _ _ ↦ rfl, fun _ hz ↦ hz.le⟩

/-- Witness that `z ↦ -z` is not Herglotz–Nevanlinna. -/
theorem not_isHerglotzNevanlinna_neg : ¬ IsHerglotzNevanlinna (fun z : ℂ ↦ -z) := fun h ↦ by
  linarith [show (-I).im = -1 by simp, h.im_nonneg (z := I) (by simp)]

/-! ### Section 2: Kac–Krein Complex Stieltjes Class `S` & Representation Theorem -/

/-- The cut complex plane $\mathbb{C} \setminus [0, \infty)$. -/
def extNonnegReals : Set ℂ := {z : ℂ | -z ∈ slitPlane}

theorem extNonnegReals_def : extNonnegReals = {z : ℂ | -z ∈ slitPlane} := by rfl

@[simp, grind =] theorem mem_extNonnegReals_iff {z : ℂ} :
    z ∈ extNonnegReals ↔ z.re < 0 ∨ z.im ≠ 0 := by
  simp [extNonnegReals, mem_slitPlane_iff]

/-- `extNonnegReals` is the complement of the closed nonnegative real half-axis. -/
theorem mem_extNonnegReals_iff_not_nonneg_real {z : ℂ} :
    z ∈ extNonnegReals ↔ ¬ (0 ≤ z.re ∧ z.im = 0) := by
  rw [mem_extNonnegReals_iff, not_and_or, not_le]

theorem isOpen_extNonnegReals : IsOpen extNonnegReals := isOpen_slitPlane.preimage continuous_neg

theorem ofReal_mem_extNonnegReals_of_neg {x : ℝ} (hx : x < 0) : (x : ℂ) ∈ extNonnegReals :=
  mem_extNonnegReals_iff.mpr (Or.inl (by simpa using hx))

theorem mem_extNonnegReals_of_im_ne_zero {z : ℂ} (hz : z.im ≠ 0) : z ∈ extNonnegReals :=
  mem_extNonnegReals_iff.mpr (Or.inr hz)

theorem ofReal_sub_ne_zero_of_mem_extNonnegReals {z : ℂ} (hz : z ∈ extNonnegReals) (t : ℝ≥0) :
    ((t : ℝ) : ℂ) - z ≠ 0 := by
  simpa [sub_eq_add_neg] using slitPlane_ne_zero (ofReal_add_mem_slitPlane hz t.coe_nonneg)

/-- A function belongs to the Kac–Krein complex Stieltjes class $\mathcal{S}$ if it is
Herglotz–Nevanlinna, holomorphic on $\mathbb{C} \setminus [0, \infty)$, and satisfies
$\mathrm{Im}(z V(z)) / \mathrm{Im}(z) \ge 0$ on $\mathbb{C} \setminus \mathbb{R}$. -/
def IsKacKreinStieltjes (V : ℂ → ℂ) : Prop :=
  IsHerglotzNevanlinna V ∧ AnalyticOnNhd ℂ V extNonnegReals ∧
    ∀ z : ℂ, z.im ≠ 0 → 0 ≤ (z * V z).im / z.im

theorem isKacKreinStieltjes_def (V : ℂ → ℂ) : IsKacKreinStieltjes V =
    (IsHerglotzNevanlinna V ∧ AnalyticOnNhd ℂ V extNonnegReals ∧
      ∀ z : ℂ, z.im ≠ 0 → 0 ≤ (z * V z).im / z.im) := by rfl

@[simp, grind =] theorem isKacKreinStieltjes_iff {V : ℂ → ℂ} : IsKacKreinStieltjes V ↔
    IsHerglotzNevanlinna V ∧ AnalyticOnNhd ℂ V extNonnegReals ∧
      ∀ z : ℂ, z.im ≠ 0 → 0 ≤ (z * V z).im / z.im := Iff.rfl

/-- A nonnegative constant `γ` and Borel measure `ν` on `ℝ≥0` represent `V` on
$\mathbb{C} \setminus [0, \infty)$ if `stieltjesWeight` is `ν`-integrable and
$V(z) = \gamma + \int_{[0, \infty)} (t - z)^{-1} \, \mathrm{d}\nu(t)$. -/
def RepresentsKacKreinStieltjes (γ : ℝ) (ν : Measure ℝ≥0) (V : ℂ → ℂ) : Prop :=
  0 ≤ γ ∧ Integrable stieltjesWeight ν ∧
    ∀ z : ℂ, z ∈ extNonnegReals → V z = (γ : ℂ) + ∫ t : ℝ≥0, (((t : ℝ) : ℂ) - z)⁻¹ ∂ν

theorem representsKacKreinStieltjes_def (γ : ℝ) (ν : Measure ℝ≥0) (V : ℂ → ℂ) :
    RepresentsKacKreinStieltjes γ ν V = (0 ≤ γ ∧ Integrable stieltjesWeight ν ∧
      ∀ z : ℂ, z ∈ extNonnegReals →
        V z = (γ : ℂ) + ∫ t : ℝ≥0, (((t : ℝ) : ℂ) - z)⁻¹ ∂ν) := by rfl

@[simp, grind =] theorem representsKacKreinStieltjes_iff {γ : ℝ} {ν : Measure ℝ≥0} {V : ℂ → ℂ} :
    RepresentsKacKreinStieltjes γ ν V ↔ 0 ≤ γ ∧ Integrable stieltjesWeight ν ∧
      ∀ z : ℂ, z ∈ extNonnegReals →
        V z = (γ : ℂ) + ∫ t : ℝ≥0, (((t : ℝ) : ℂ) - z)⁻¹ ∂ν := Iff.rfl

/-- For `ν` with integrable Stieltjes weight and `z ∈ extNonnegReals`, `t ↦ (t - z)⁻¹` is
`ν`-integrable. -/
theorem integrable_sub_inv_of_mem_extNonnegReals {ν : Measure ℝ≥0}
    (hν : Integrable stieltjesWeight ν) {z : ℂ} (hz : z ∈ extNonnegReals) :
    Integrable (fun t : ℝ≥0 ↦ (((t : ℝ) : ℂ) - z)⁻¹) ν :=
  (integrable_inv_add_of_mem_slitPlane hν hz).congr (.of_forall fun _ ↦ by ring_nf)

private lemma integrable_sub_inv_of_neg {ν : Measure ℝ≥0} (hν : Integrable stieltjesWeight ν)
    {x : ℝ} (hx : x < 0) : Integrable (fun t : ℝ≥0 ↦ ((t : ℝ) - x)⁻¹) ν := by
  simpa [sub_eq_add_neg, add_comm] using integrable_inv_add hν (neg_pos.mpr hx)

private lemma stieltjesExtension_eq_formula {μ : Measure ℝ≥0} (hμ0 : μ {0} = 0)
    (hμ : Integrable stieltjesWeight μ) (a b : ℝ≥0) {w : ℂ} (hw : w ∈ slitPlane) :
    stieltjesExtension μ a b w =
      ((a : ℝ) : ℂ) / w + ((b : ℝ) : ℂ) + ∫ x : ℝ≥0, (w + ((x : ℝ) : ℂ))⁻¹ ∂μ := by
  have hF_an : AnalyticOnNhd ℂ (fun z : ℂ ↦ ((a : ℝ) : ℂ) / z + ((b : ℝ) : ℂ) +
      ∫ x : ℝ≥0, (z + ((x : ℝ) : ℂ))⁻¹ ∂μ) slitPlane := DifferentiableOn.analyticOnNhd (fun z hz ↦
    ((((hasDerivAt_inv (slitPlane_ne_zero hz)).const_mul ((a : ℝ) : ℂ)).congr_of_eventuallyEq
      (.of_forall fun _ ↦ (div_eq_mul_inv _ _).symm)).add_const ((b : ℝ) : ℂ) |>.add
      (hasDerivAt_integral_inv_add hμ hz)).differentiableAt.differentiableWithinAt) isOpen_slitPlane
  refine ((representsStieltjes_iff.mpr ⟨hμ0, hμ, fun _ _ ↦ rfl⟩ :
    RepresentsStieltjes μ a b (fun t ↦ (a : ℝ) / t + (b : ℝ) + ∫ x, (t + (x : ℝ))⁻¹ ∂μ))
      |>.eqOn_stieltjesExtension hF_an (fun t _ ↦ ?_) hw).symm
  simp only [ofReal_add, ofReal_div, ← integral_complex_ofReal]
  congr 1; exact integral_congr_ae (.of_forall fun _ ↦ by push_cast; rfl)
namespace RepresentsKacKreinStieltjes
variable {γ γ₁ γ₂ : ℝ} {ν ν₁ ν₂ : Measure ℝ≥0} {V : ℂ → ℂ}
lemma nonneg_const (h : RepresentsKacKreinStieltjes γ ν V) : 0 ≤ γ := h.1

lemma integrable_weight (h : RepresentsKacKreinStieltjes γ ν V) :
    Integrable stieltjesWeight ν := h.2.1

lemma eq_add_integral (h : RepresentsKacKreinStieltjes γ ν V) {z : ℂ} (hz : z ∈ extNonnegReals) :
    V z = (γ : ℂ) + ∫ t : ℝ≥0, (((t : ℝ) : ℂ) - z)⁻¹ ∂ν := h.2.2 z hz

/-- Bridge between a Kac–Krein representation and `TauCeti.stieltjesExtension` at `-z`. -/
theorem eq_stieltjesExtension (h : RepresentsKacKreinStieltjes γ ν V) {z : ℂ}
    (hz : z ∈ extNonnegReals) :
    V z = stieltjesExtension (ν.restrict {(0 : ℝ≥0)}ᶜ) (ν.real {0}).toNNReal γ.toNNReal (-z) := by
  rw [h.eq_add_integral hz, stieltjesExtension_eq_formula (by simp) h.integrable_weight.restrict
    _ _ hz, show ∫ t : ℝ≥0, (((t : ℝ) : ℂ) - z)⁻¹ ∂ν = (ν.real {0} : ℂ) * (-z)⁻¹ +
        ∫ t : ℝ≥0, (-z + ((t : ℝ) : ℂ))⁻¹ ∂(ν.restrict {(0 : ℝ≥0)}ᶜ) by
      have hi := integrable_sub_inv_of_mem_extNonnegReals h.integrable_weight hz
      conv_lhs => rw [← Measure.restrict_add_restrict_compl (μ := ν) (measurableSet_singleton 0)]
      rw [integral_add_measure hi.restrict hi.restrict, integral_singleton]
      simp only [NNReal.coe_zero, ofReal_zero, zero_sub, real_smul, add_right_inj]
      exact integral_congr_ae (.of_forall fun _ ↦ by ring_nf),
    Real.coe_toNNReal _ measureReal_nonneg, Real.coe_toNNReal _ h.nonneg_const, div_eq_mul_inv]
  ring

/-- A Kac–Krein represented function belongs to `IsKacKreinStieltjes`. -/
theorem isKacKreinStieltjes (h : RepresentsKacKreinStieltjes γ ν V) : IsKacKreinStieltjes V := by
  set μ := ν.restrict {(0 : ℝ≥0)}ᶜ; set a := (ν.real {0}).toNNReal; set b := γ.toNNReal
  have heq : EqOn V (fun z ↦ stieltjesExtension μ a b (-z)) extNonnegReals :=
    fun _ hz ↦ h.eq_stieltjesExtension hz
  have hAn : AnalyticOnNhd ℂ V extNonnegReals := fun z hz ↦
    ((analyticOnNhd_stieltjesExtension (-z) hz).comp analyticAt_id.neg).congr
      (Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨extNonnegReals, isOpen_extNonnegReals.mem_nhds hz, fun _ hw ↦ (heq hw).symm⟩)
  refine ⟨⟨hAn.mono fun _ hz ↦ mem_extNonnegReals_of_im_ne_zero hz, fun z hz ↦ ?_, fun z hz ↦ ?_⟩,
    hAn, fun z hz ↦ ?_⟩
  · rw [heq (mem_extNonnegReals_of_im_ne_zero (by simp [hz])),
      heq (mem_extNonnegReals_of_im_ne_zero hz)]
    dsimp only; rw [← map_neg, stieltjesExtension_conj]
  · rw [heq (mem_extNonnegReals_of_im_ne_zero hz.ne')]
    have hle := im_mul_im_stieltjesExtension_nonpos μ a b (-z)
    rw [neg_im, neg_mul, neg_nonpos] at hle; exact nonneg_of_mul_nonneg_right hle hz
  · rw [heq (mem_extNonnegReals_of_im_ne_zero hz)]
    have h1 := im_mul_im_mul_stieltjesExtension_nonneg μ a b (-z)
    rw [show (-z) * stieltjesExtension μ a b (-z) = -(z * stieltjesExtension μ a b (-z)) by ring,
      neg_im, neg_im, neg_mul_neg] at h1
    exact (lt_or_gt_of_ne hz).elim
      (fun hlt ↦ div_nonneg_of_nonpos (nonpos_of_mul_nonneg_right h1 hlt) hlt.le)
      fun hgt ↦ div_nonneg (nonneg_of_mul_nonneg_right h1 hgt) hgt.le

/-- Exact imaginary part formula: `Im (V z) = Im z * ∫ (‖t - z‖²)⁻¹ ∂ν`. -/
theorem im_eq (h : RepresentsKacKreinStieltjes γ ν V) {z : ℂ} (hz : z ∈ extNonnegReals) :
    (V z).im = z.im * ∫ t : ℝ≥0, (normSq (((t : ℝ) : ℂ) - z))⁻¹ ∂ν := by
  rw [h.eq_add_integral hz, add_im, ofReal_im, zero_add, ← RCLike.im_to_complex,
    ← integral_im (integrable_sub_inv_of_mem_extNonnegReals h.integrable_weight hz),
    ← integral_const_mul]
  exact integral_congr_ae (.of_forall fun _ ↦ by simp [div_eq_mul_inv])

/-- A represented Kac–Krein function is real-valued on `(-∞, 0)`. -/
theorem im_ofReal_eq_zero (h : RepresentsKacKreinStieltjes γ ν V) {x : ℝ} (hx : x < 0) :
    (V (x : ℂ)).im = 0 := by rw [h.im_eq (ofReal_mem_extNonnegReals_of_neg hx)]; simp

/-- Real part formula on `(-∞, 0)`. -/
theorem re_ofReal_eq (h : RepresentsKacKreinStieltjes γ ν V) {x : ℝ} (hx : x < 0) :
    (V (x : ℂ)).re = γ + ∫ t : ℝ≥0, ((t : ℝ) - x)⁻¹ ∂ν := by
  have hxe := ofReal_mem_extNonnegReals_of_neg hx
  rw [h.eq_add_integral hxe, add_re, ofReal_re, ← RCLike.re_to_complex,
    ← integral_re (integrable_sub_inv_of_mem_extNonnegReals h.integrable_weight hxe)]
  congr 1; exact integral_congr_ae (.of_forall fun t ↦ by
    dsimp only; rw [show ((t : ℝ) : ℂ) - (x : ℂ) = (((t : ℝ) - x : ℝ) : ℂ) by push_cast; rfl,
      ← ofReal_inv, RCLike.re_to_complex, ofReal_re])

/-- `x ↦ (V x).re` is nondecreasing on `(-∞, 0)`. -/
theorem monotoneOn_re_Iio_zero (h : RepresentsKacKreinStieltjes γ ν V) :
    MonotoneOn (fun x : ℝ ↦ (V (x : ℂ)).re) (Iio 0) := fun x hx y hy hxy ↦ by
  dsimp only; rw [h.re_ofReal_eq hx, h.re_ofReal_eq hy]
  linarith [integral_mono (integrable_sub_inv_of_neg h.integrable_weight hx)
    (integrable_sub_inv_of_neg h.integrable_weight hy) fun t ↦
      inv_anti₀ (by linarith [t.coe_nonneg, mem_Iio.mp hy]) (by linarith)]

/-- `x ↦ (V x).re` is strictly increasing on `(-∞, 0)` whenever `ν ≠ 0`. -/
theorem strictMonoOn_re_Iio_zero (h : RepresentsKacKreinStieltjes γ ν V) (hν : ν ≠ 0) :
    StrictMonoOn (fun x : ℝ ↦ (V (x : ℂ)).re) (Iio 0) := fun x hx y hy hxy ↦ by
  dsimp only; rw [h.re_ofReal_eq hx, h.re_ofReal_eq hy]
  have hx' := integrable_sub_inv_of_neg h.integrable_weight hx
  have hy' := integrable_sub_inv_of_neg h.integrable_weight hy
  have hd (t : ℝ≥0) : 0 < ((t : ℝ) - y)⁻¹ - ((t : ℝ) - x)⁻¹ :=
    sub_pos.mpr (inv_strictAnti₀ (by linarith [t.coe_nonneg, mem_Iio.mp hy]) (by linarith))
  have hgt : 0 < ∫ t : ℝ≥0, (((t : ℝ) - y)⁻¹ - ((t : ℝ) - x)⁻¹) ∂ν := lt_of_not_ge fun hle ↦
    hν (MeasureTheory.measure_eq_zero_of_integral_eq_zero_of_ae_pos (.of_forall hd) (hy'.sub hx')
      (le_antisymm hle (integral_nonneg fun t ↦ (hd t).le)))
  rw [integral_sub hy' hx'] at hgt; linarith

/-- As `x → -∞`, `(V x).re → γ`. -/
theorem tendsto_re_atBot (h : RepresentsKacKreinStieltjes γ ν V) :
    Tendsto (fun x : ℝ ↦ (V (x : ℂ)).re) atBot (𝓝 γ) := by
  refine ((by simpa using (tendsto_integral_inv_add_atTop_nhds_zero
      h.integrable_weight).const_add γ :
    Tendsto (fun s : ℝ ↦ γ + ∫ t : ℝ≥0, (s + (t : ℝ))⁻¹ ∂ν) atTop (𝓝 γ)).comp
      tendsto_neg_atBot_atTop).congr' ?_
  filter_upwards [eventually_lt_atBot (0 : ℝ)] with x hx
  simp only [Function.comp_apply, h.re_ofReal_eq hx]
  congr 1; exact integral_congr_ae (.of_forall fun _ ↦ by ring_nf)

/-- **Uniqueness of the Kac–Krein representation.** -/
protected theorem unique (h₁ : RepresentsKacKreinStieltjes γ₁ ν₁ V)
    (h₂ : RepresentsKacKreinStieltjes γ₂ ν₂ V) : γ₁ = γ₂ ∧ ν₁ = ν₂ := by
  have hγ := tendsto_nhds_unique h₁.tendsto_re_atBot h₂.tendsto_re_atBot
  refine ⟨hγ, Measure.ext_of_integral_inv_add_eventuallyEq h₁.integrable_weight h₂.integrable_weight
    ?_⟩
  filter_upwards [isOpen_Ioi.mem_nhds (mem_Ioi.mpr one_pos)] with s hs
  have hEq : ∫ t : ℝ≥0, ((t : ℝ) - -s)⁻¹ ∂ν₁ = ∫ t : ℝ≥0, ((t : ℝ) - -s)⁻¹ ∂ν₂ := by
    linarith [h₁.re_ofReal_eq (neg_lt_zero.mpr hs), h₂.re_ofReal_eq (neg_lt_zero.mpr hs)]
  simpa only [sub_neg_eq_add, add_comm] using hEq
end RepresentsKacKreinStieltjes

private lemma tendsto_add_ofReal_mul_I (x : ℝ) :
    Tendsto (fun y : ℝ ↦ (x : ℂ) + (y : ℂ) * I) (𝓝[>] 0) (𝓝 (x : ℂ)) :=
  ((by fun_prop : Continuous fun y : ℝ ↦ (x : ℂ) + (y : ℂ) * I).tendsto' 0 (x : ℂ)
    (by simp)).mono_left nhdsWithin_le_nhds

/-- **Kac–Krein Representation Theorem.** `V` belongs to `IsKacKreinStieltjes` iff it admits a
representation $V(z) = \gamma + \int_{[0, \infty)} (t - z)^{-1} \, \mathrm{d}\nu(t)$ on
$\mathbb{C} \setminus [0, \infty)$ with $\gamma \ge 0$ and integrable Stieltjes weight. -/
theorem isKacKreinStieltjes_iff_exists_representsKacKreinStieltjes {V : ℂ → ℂ} :
    IsKacKreinStieltjes V ↔ ∃ (γ : ℝ) (ν : Measure ℝ≥0), RepresentsKacKreinStieltjes γ ν V := by
  refine ⟨fun ⟨hHN, hAn, hprod⟩ ↦ ?_, fun ⟨_, _, hrep⟩ ↦ hrep.isKacKreinStieltjes⟩
  have hcont (t : ℝ) (ht : 0 < t) : ContinuousAt V (-(t : ℂ)) := hAn.continuousOn.continuousAt
    (isOpen_extNonnegReals.mem_nhds (mem_extNonnegReals_iff.mpr (Or.inl (by simp [ht]))))
  have hpath (t : ℝ) : Tendsto (fun y : ℝ ↦ -(t : ℂ) + (y : ℂ) * I) (𝓝[>] 0) (𝓝 (-(t : ℂ))) := by
    simpa only [ofReal_neg] using tendsto_add_ofReal_mul_I (-t)
  have hV_lim (t : ℝ) (ht : 0 < t) := (hcont t ht).tendsto.comp (hpath t)
  have hV_real (t : ℝ) (ht : 0 < t) : (V (-(t : ℂ))).im = 0 := by
    have hpc := (continuous_conj.tendsto _).comp (hpath t); rw [map_neg, conj_ofReal] at hpc
    have hself := congrArg Complex.im (tendsto_nhds_unique ((hcont t ht).tendsto.comp hpc)
      (((continuous_conj.tendsto _).comp (hV_lim t ht)).congr'
        (eventually_nhdsWithin_of_forall fun y hy ↦ (hHN.map_conj (by simp [hy.ne'])).symm)))
    rw [conj_im] at hself; linarith
  have hV_nn (t : ℝ) (ht : 0 < t) : 0 ≤ (V (-(t : ℂ))).re := by
    refine ge_of_tendsto ((Complex.continuous_re.tendsto _).comp (hV_lim t ht))
      (eventually_nhdsWithin_of_forall fun ε hε ↦ ?_)
    have hεp : 0 < ε := mem_Ioi.mp hε; dsimp only [Function.comp_apply]
    set z : ℂ := -(t : ℂ) + (ε : ℂ) * I; have hzim : z.im = ε := by simp [z]
    have h2 : 0 ≤ (z * V z).im := (div_nonneg_iff.mp (hzim ▸ hprod z (hzim ▸ hεp.ne'))).elim (·.1)
      fun h ↦ absurd h.2 (not_le.mpr hεp)
    rw [mul_im, show z.re = -t by simp [z], hzim] at h2
    nlinarith [hHN.im_nonneg (hzim ▸ hεp)]
  obtain ⟨g, hg, hgeq⟩ := exists_isCompleteBernsteinFunction_eqOn_of_analyticOnNhd
    (f := fun t : ℝ ↦ t * (V (-(t : ℂ))).re)
    (fun w hw ↦ analyticAt_id.mul
      ((hAn (-w) (by simpa [extNonnegReals] using hw)).comp analyticAt_id.neg))
    (fun t ht ↦ Complex.ext (by simp) (by simp [hV_real t ht]))
    (fun w hw ↦ by
      have hwpos : 0 < w.im := hw; have h1 := hprod (-w) (by simp [hwpos.ne'])
      rw [neg_mul, neg_im, neg_im, neg_div_neg_eq] at h1
      exact (div_nonneg_iff.mp h1).elim (·.1) fun h ↦ absurd h.2 (not_le.mpr hwpos))
    fun t ht ↦ mul_nonneg ht.le (hV_nn t ht)
  obtain ⟨a, b, μ, hrepSt⟩ := isStieltjesFunction_iff.mp
    (isStieltjesFunction_iff_exists_isCompleteBernsteinFunction_eqOn_mul.mpr ⟨g, hg, hgeq⟩)
  have heqOn : EqOn (fun w ↦ V (-w)) (stieltjesExtension μ a b) slitPlane :=
    hrepSt.eqOn_stieltjesExtension
      (fun w hw ↦ (hAn (-w) (by simpa [extNonnegReals] using hw)).comp analyticAt_id.neg)
      fun t ht ↦ Complex.ext rfl (by simp [hV_real t ht])
  have hdirac : Integrable stieltjesWeight ((a : ℝ≥0∞) • Measure.dirac (0 : ℝ≥0)) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.coe_ne_top
  refine ⟨(b : ℝ), (a : ℝ≥0∞) • Measure.dirac 0 + μ, b.coe_nonneg,
    hdirac.add_measure hrepSt.integrable_weight, fun z hz ↦ ?_⟩
  have h1 := heqOn hz; dsimp only at h1; rw [neg_neg] at h1
  rw [h1, stieltjesExtension_eq_formula hrepSt.measure_singleton_zero hrepSt.integrable_weight
    a b hz, integral_add_measure (integrable_sub_inv_of_mem_extNonnegReals hdirac hz)
    (integrable_sub_inv_of_mem_extNonnegReals hrepSt.integrable_weight hz), integral_smul_measure,
    integral_dirac, show ∫ t : ℝ≥0, (((t : ℝ) : ℂ) - z)⁻¹ ∂μ = ∫ t : ℝ≥0, (-z + ((t : ℝ) : ℂ))⁻¹ ∂μ
      from integral_congr_ae (.of_forall fun _ ↦ by ring_nf)]
  simp only [ENNReal.coe_toReal, NNReal.coe_zero, ofReal_zero, zero_sub, real_smul,
    div_eq_mul_inv]; ring

/-! ### Section 3: Unbounded-Variation Subclass `S₀(R)` -/

/-- The unbounded-variation subclass $\mathcal{S}_0(R)$ consists of Kac–Krein Stieltjes transforms
whose representing measure has infinite total mass $\nu([0, \infty)) = \infty$. -/
def IsUnboundedStieltjes (V : ℂ → ℂ) : Prop :=
  ∃ (γ : ℝ) (ν : Measure ℝ≥0), RepresentsKacKreinStieltjes γ ν V ∧ ν univ = ⊤

theorem isUnboundedStieltjes_def (V : ℂ → ℂ) : IsUnboundedStieltjes V =
    ∃ (γ : ℝ) (ν : Measure ℝ≥0), RepresentsKacKreinStieltjes γ ν V ∧ ν univ = ⊤ := by rfl

@[simp, grind =] theorem isUnboundedStieltjes_iff {V : ℂ → ℂ} : IsUnboundedStieltjes V ↔
    ∃ (γ : ℝ) (ν : Measure ℝ≥0), RepresentsKacKreinStieltjes γ ν V ∧ ν univ = ⊤ := Iff.rfl
namespace IsUnboundedStieltjes
variable {V : ℂ → ℂ}
/-- Every function in `S₀(R)` belongs to the Kac–Krein class `S`. -/
theorem isKacKreinStieltjes (hV : IsUnboundedStieltjes V) : IsKacKreinStieltjes V :=
  let ⟨_, _, hrep, _⟩ := hV; hrep.isKacKreinStieltjes

/-- Every function in `S₀(R)` has strictly positive imaginary part on `ℂ_+`. -/
theorem im_pos (hV : IsUnboundedStieltjes V) {z : ℂ} (hz : 0 < z.im) : 0 < (V z).im := by
  obtain ⟨γ, ν, hrep, htop⟩ := hV; have hze := mem_extNonnegReals_of_im_ne_zero hz.ne'
  rw [hrep.im_eq hze]
  have hpk (t : ℝ≥0) : 0 < (normSq (((t : ℝ) : ℂ) - z))⁻¹ :=
    inv_pos.mpr (normSq_pos.mpr (ofReal_sub_ne_zero_of_mem_extNonnegReals hze t))
  refine mul_pos hz (lt_of_not_ge fun hle ↦ ?_)
  have h0 := MeasureTheory.measure_eq_zero_of_integral_eq_zero_of_ae_pos (.of_forall hpk)
    (((integrable_sub_inv_of_mem_extNonnegReals hrep.integrable_weight hze).im.const_mul
      z.im⁻¹).congr (.of_forall fun _ ↦ by
        simp only [RCLike.im_to_complex, inv_im, sub_im, ofReal_im, zero_sub, neg_neg]
        field_simp [hz.ne'])) (le_antisymm hle (integral_nonneg fun t ↦ (hpk t).le))
  simp [h0] at htop
end IsUnboundedStieltjes
/-- On the positive imaginary axis, `y * Im V(i y) = ∫ y² / (t² + y²) ∂ν`. -/
theorem RepresentsKacKreinStieltjes.mul_im_I_mul_eq {γ : ℝ} {ν : Measure ℝ≥0} {V : ℂ → ℂ}
    (h : RepresentsKacKreinStieltjes γ ν V) {y : ℝ} (hy : 0 < y) :
    y * (V (I * (y : ℂ))).im = ∫ t : ℝ≥0, y ^ 2 / ((t : ℝ) ^ 2 + y ^ 2) ∂ν := by
  rw [h.im_eq (mem_extNonnegReals_of_im_ne_zero (by simp [hy.ne']))]
  simp only [mul_im, I_re, ofReal_im, mul_zero, I_im, ofReal_re, one_mul, zero_add, ← mul_assoc,
    ← integral_const_mul]
  exact integral_congr_ae (.of_forall fun t ↦ by
    dsimp only; rw [show normSq (((t : ℝ) : ℂ) - I * (y : ℂ)) = (t : ℝ) ^ 2 + y ^ 2 by
      simp [normSq_apply]; ring]; ring)

/-- **Measure-free asymptotic characterization of `S₀(R)`.** `V ∈ S₀(R)` iff
`y * Im V(i y) → +∞` as `y → +∞`. -/
theorem isUnboundedStieltjes_iff_tendsto_mul_im_atTop {V : ℂ → ℂ} (hV : IsKacKreinStieltjes V) :
    IsUnboundedStieltjes V ↔ Tendsto (fun y : ℝ ↦ y * (V (I * (y : ℂ))).im) atTop atTop := by
  obtain ⟨γ, ν, hrep⟩ := isKacKreinStieltjes_iff_exists_representsKacKreinStieltjes.mp hV
  have hint_y (y : ℝ) (hy : 0 < y) : Integrable (fun t : ℝ≥0 ↦ y ^ 2 / ((t : ℝ) ^ 2 + y ^ 2)) ν :=
    ((integrable_sub_inv_of_mem_extNonnegReals (z := I * (y : ℂ)) hrep.integrable_weight
      (mem_extNonnegReals_of_im_ne_zero (by simp [hy.ne']))).im.const_mul y).congr
      (.of_forall fun t ↦ by
        dsimp only; rw [RCLike.im_to_complex, inv_im, show normSq (((t : ℝ) : ℂ) - I * (y : ℂ)) =
          (t : ℝ) ^ 2 + y ^ 2 by simp [normSq_apply]; ring]
        simp only [sub_im, ofReal_im, mul_im, I_re, mul_zero, I_im, ofReal_re, one_mul, zero_add,
          zero_sub, neg_neg]; ring)
  constructor
  · rintro ⟨_, _, hrep', htop'⟩; obtain ⟨rfl, rfl⟩ := hrep.unique hrep'
    rw [tendsto_atTop_atTop]; intro M
    have hm : Monotone (fun n : ℕ ↦ Iic (n : ℝ≥0)) := fun _ _ hmn _ ht ↦
      ht.trans (Nat.cast_le.mpr hmn)
    have hsup : ⨆ n : ℕ, ν (Iic (n : ℝ≥0)) = ⊤ := by
      rw [← hm.measure_iUnion, show (⋃ n : ℕ, Iic (n : ℝ≥0)) = univ by
        ext t; simp only [mem_iUnion, mem_Iic, mem_univ, iff_true]
        obtain ⟨n, hn⟩ := exists_nat_ge (t : ℝ); exact ⟨n, by exact_mod_cast hn⟩, htop']
    obtain ⟨N, hN⟩ := lt_iSup_iff.mp (hsup ▸ ENNReal.ofReal_lt_top (r := 2 * max M 0))
    have hNfin : ν (Iic (N : ℝ≥0)) ≠ ⊤ := fun hinf ↦ by
      have h2 := setLIntegral_mono' (μ := ν) measurableSet_Iic fun x (hx : x ∈ Iic (N : ℝ≥0)) ↦
        (by rw [stieltjesWeight_apply, Real.eNorm_eq_ofReal (by positivity)]
            exact ENNReal.ofReal_le_ofReal (inv_anti₀ (by positivity)
              (by linarith [show (x : ℝ) ≤ (N : ℝ) by exact_mod_cast hx])) :
          ENNReal.ofReal ((1 + (N : ℝ))⁻¹) ≤ ‖stieltjesWeight x‖ₑ)
      rw [lintegral_const, Measure.restrict_apply_univ, hinf,
        ENNReal.mul_top (ENNReal.ofReal_ne_zero_iff.mpr (by positivity))] at h2
      exact (lt_of_le_of_lt h2 (hrep.integrable_weight.restrict (s := Iic (N : ℝ≥0))).2).false
    refine ⟨max (N : ℝ) 1, fun y hy ↦ ?_⟩
    have hypos : 0 < y := lt_of_lt_of_le one_pos ((le_max_right _ _).trans hy)
    rw [hrep.mul_im_I_mul_eq hypos]
    have h1 := setIntegral_mono_on (integrableOn_const (C := (1 / 2 : ℝ)) hNfin)
      (hint_y y hypos).integrableOn measurableSet_Iic fun t ht ↦ by
        have htN : (t : ℝ) ≤ y := (show (t : ℝ) ≤ (N : ℝ) by exact_mod_cast ht).trans
          ((le_max_left _ _).trans hy)
        rw [div_le_div_iff₀ two_pos (by positivity)]; nlinarith [t.coe_nonneg]
    have h2 := setIntegral_le_integral (hint_y y hypos) (.of_forall fun _ ↦ by positivity)
      (s := Iic (N : ℝ≥0))
    have hreal : 2 * max M 0 ≤ ν.real (Iic (N : ℝ≥0)) := by
      rw [Measure.real, ← ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * max M 0)]
      exact ENNReal.toReal_mono hNfin hN.le
    rw [setIntegral_const, smul_eq_mul] at h1; linarith [le_max_left M 0]
  · intro htend; refine ⟨γ, ν, hrep, ?_⟩; by_contra hne_top
    have _ : IsFiniteMeasure ν := ⟨lt_top_iff_ne_top.mpr hne_top⟩
    have hle : ∀ᶠ y : ℝ in atTop, y * (V (I * (y : ℂ))).im ≤ ν.real univ := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
      rw [hrep.mul_im_I_mul_eq hy]
      exact (integral_mono (hint_y y hy) (integrable_const 1) fun t ↦
        (div_le_one (by positivity)).mpr (by nlinarith [sq_nonneg (t : ℝ)])).trans_eq (by simp)
    obtain ⟨_, h1, h2⟩ := (hle.and (htend.eventually (eventually_gt_atTop (ν.real univ)))).exists
    linarith

/-! ### Section 4: Sectorial Pick Subclasses `S^β` and Boundary Subclasses `S^{β₁, β₂}` -/

/-- The sectorial Pick kernel of angle `β` associated to `V : ℂ → ℂ`. -/
def sectorialPickKernel (β : ℝ) (V : ℂ → ℂ) (z w : ℂ) : ℂ :=
  (z * V z - conj w * V (conj w)) / (z - conj w) - (Real.cot β : ℂ) * V (conj w) * V z

theorem sectorialPickKernel_def (β : ℝ) (V : ℂ → ℂ) (z w : ℂ) : sectorialPickKernel β V z w =
    (z * V z - conj w * V (conj w)) / (z - conj w) - (Real.cot β : ℂ) * V (conj w) * V z := by rfl

@[simp, grind =] theorem sectorialPickKernel_apply (β : ℝ) (V : ℂ → ℂ) (z w : ℂ) :
    sectorialPickKernel β V z w = (z * V z - conj w * V (conj w)) / (z - conj w) -
      (Real.cot β : ℂ) * V (conj w) * V z := by rfl

/-- A Kac–Krein Stieltjes function belongs to $\mathcal{S}^\beta$ ($\beta \in (0, \pi/2)$) if its
sectorial Pick kernel is positive semidefinite on $\mathbb{C}_+$. -/
def IsSectorialStieltjes (β : ℝ) (V : ℂ → ℂ) : Prop :=
  β ∈ Ioo 0 (Real.pi / 2) ∧ IsKacKreinStieltjes V ∧
    ∀ (n : ℕ) (z : Fin n → ℂ), (∀ k, 0 < (z k).im) → ∀ (h : Fin n → ℂ),
      0 ≤ (∑ k : Fin n, ∑ l : Fin n,
        sectorialPickKernel β V (z k) (z l) * h k * conj (h l)).re

theorem isSectorialStieltjes_def (β : ℝ) (V : ℂ → ℂ) : IsSectorialStieltjes β V =
    (β ∈ Ioo 0 (Real.pi / 2) ∧ IsKacKreinStieltjes V ∧
      ∀ (n : ℕ) (z : Fin n → ℂ), (∀ k, 0 < (z k).im) → ∀ (h : Fin n → ℂ),
        0 ≤ (∑ k : Fin n, ∑ l : Fin n,
          sectorialPickKernel β V (z k) (z l) * h k * conj (h l)).re) := by rfl

@[simp, grind =] theorem isSectorialStieltjes_iff {β : ℝ} {V : ℂ → ℂ} : IsSectorialStieltjes β V ↔
    β ∈ Ioo 0 (Real.pi / 2) ∧ IsKacKreinStieltjes V ∧
      ∀ (n : ℕ) (z : Fin n → ℂ), (∀ k, 0 < (z k).im) → ∀ (h : Fin n → ℂ),
        0 ≤ (∑ k : Fin n, ∑ l : Fin n,
          sectorialPickKernel β V (z k) (z l) * h k * conj (h l)).re := Iff.rfl

private lemma double_sum_mul_conj {n : ℕ} (c : ℂ) (a : Fin n → ℂ) :
    (∑ k : Fin n, ∑ l : Fin n, c * a k * conj (a l)) =
      c * ((∑ k : Fin n, a k) * conj (∑ l : Fin n, a l)) := by
  rw [map_sum, Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma sub_conj_ne_zero {z₁ z₂ : ℂ} (hz₁ : 0 < z₁.im) (hz₂ : 0 < z₂.im) :
    z₁ - conj z₂ ≠ 0 := fun h0 ↦ by
  have := congrArg Complex.im h0; simp only [sub_im, conj_im, sub_neg_eq_add, zero_im] at this
  linarith

/-- Angle monotonicity $\mathcal{S}^{\beta_1} \subseteq \mathcal{S}^{\beta_2}$ for
$0 < \beta_1 \le \beta_2 < \pi/2$. -/
theorem IsSectorialStieltjes.mono {β₁ β₂ : ℝ} {V : ℂ → ℂ}
    (h12 : β₁ ≤ β₂) (hβ₂ : β₂ < Real.pi / 2) (hV : IsSectorialStieltjes β₁ V) :
    IsSectorialStieltjes β₂ V := by
  obtain ⟨⟨hβ₁0, hβ₁pi⟩, hKK, hpos⟩ := hV
  refine ⟨⟨lt_of_lt_of_le hβ₁0 h12, hβ₂⟩, hKK, fun n z hz h ↦ ?_⟩
  have hcot : Real.cot β₂ ≤ Real.cot β₁ := by
    rw [Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin,
      div_le_div_iff₀ (Real.sin_pos_of_pos_of_lt_pi (lt_of_lt_of_le hβ₁0 h12) (by linarith))
        (Real.sin_pos_of_pos_of_lt_pi hβ₁0 (by linarith))]
    have hsub := Real.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr h12) (by linarith)
    rw [Real.sin_sub] at hsub; linarith
  have hre := congrArg Complex.re (show
      (∑ k : Fin n, ∑ l : Fin n, sectorialPickKernel β₂ V (z k) (z l) * h k * conj (h l)) -
      (∑ k : Fin n, ∑ l : Fin n, sectorialPickKernel β₁ V (z k) (z l) * h k * conj (h l)) =
      ((Real.cot β₁ - Real.cot β₂ : ℝ) : ℂ) *
        ((∑ k : Fin n, V (z k) * h k) * conj (∑ l : Fin n, V (z l) * h l)) by
    rw [← double_sum_mul_conj, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun l _ ↦ by
      simp only [sectorialPickKernel_apply, hKK.1.map_conj (hz l).ne', map_mul, ofReal_sub]; ring)
  rw [sub_re, re_ofReal_mul, mul_conj, ofReal_re] at hre
  linarith [hpos n z hz h, mul_nonneg (sub_nonneg.mpr hcot) (normSq_nonneg (∑ k, V (z k) * h k))]

private lemma integrable_kacKrein_pair {ν : Measure ℝ≥0} (hν : Integrable stieltjesWeight ν)
    {z₁ z₂ : ℂ} (hz₁ : 0 < z₁.im) (hz₂ : 0 < z₂.im) (c₁ c₂ : ℂ) :
    Integrable (fun t : ℝ≥0 ↦
      (((t : ℝ) : ℂ) / ((((t : ℝ) : ℂ) - z₁) * (((t : ℝ) : ℂ) - conj z₂))) * c₁ * c₂) ν := by
  have hze₁ := mem_extNonnegReals_of_im_ne_zero hz₁.ne'
  have hzc₂ : conj z₂ ∈ extNonnegReals := mem_extNonnegReals_of_im_ne_zero (by simp [hz₂.ne'])
  exact (((((integrable_sub_inv_of_mem_extNonnegReals hν hze₁).const_mul z₁).sub
    ((integrable_sub_inv_of_mem_extNonnegReals hν hzc₂).const_mul (conj z₂))).div_const
    (z₁ - conj z₂)).mul_const c₁ |>.mul_const c₂).congr (.of_forall fun t ↦ by
      dsimp only [Pi.sub_apply]; field_simp [ofReal_sub_ne_zero_of_mem_extNonnegReals hze₁ t,
        ofReal_sub_ne_zero_of_mem_extNonnegReals hzc₂ t, sub_conj_ne_zero hz₁ hz₂]; ring)

private lemma double_sum_kacKrein_eq {n : ℕ} (z h : Fin n → ℂ) (t : ℝ≥0) :
    (∑ k : Fin n, ∑ l : Fin n,
      (((t : ℝ) : ℂ) / ((((t : ℝ) : ℂ) - z k) * (((t : ℝ) : ℂ) - conj (z l)))) *
        h k * conj (h l)) =
    (((t : ℝ) * normSq (∑ k : Fin n, h k / (((t : ℝ) : ℂ) - z k)) : ℝ) : ℂ) := by
  rw [ofReal_mul, ← mul_conj, ← double_sum_mul_conj]
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by
    simp only [div_eq_mul_inv, mul_inv, map_mul, map_inv₀, map_sub, conj_ofReal]; ring

/-- Exact integral identity for the sectorial Pick quadratic form of a Kac–Krein transform. -/
theorem RepresentsKacKreinStieltjes.sectorialPick_quadratic_eq {γ : ℝ} {ν : Measure ℝ≥0}
    {V : ℂ → ℂ} (hrep : RepresentsKacKreinStieltjes γ ν V) (β : ℝ)
    {n : ℕ} (z : Fin n → ℂ) (hz : ∀ k, 0 < (z k).im) (h : Fin n → ℂ) :
    (∑ k : Fin n, ∑ l : Fin n, sectorialPickKernel β V (z k) (z l) * h k * conj (h l)).re =
      γ * normSq (∑ k : Fin n, h k) +
      (∫ t : ℝ≥0, (t : ℝ) * normSq (∑ k : Fin n, h k / (((t : ℝ) : ℂ) - z k)) ∂ν) -
      Real.cot β * normSq (∑ k : Fin n, V (z k) * h k) := by
  have hze k := mem_extNonnegReals_of_im_ne_zero (hz k).ne'
  have hzc k : conj (z k) ∈ extNonnegReals :=
    mem_extNonnegReals_of_im_ne_zero (by simp [(hz k).ne'])
  have hker (k l : Fin n) :
      (z k * V (z k) - conj (z l) * V (conj (z l))) / (z k - conj (z l)) = (γ : ℂ) +
        ∫ t : ℝ≥0, (((t : ℝ) : ℂ) / ((((t : ℝ) : ℂ) - z k) * (((t : ℝ) : ℂ) - conj (z l)))) ∂ν := by
    rw [hrep.eq_add_integral (hze k), hrep.eq_add_integral (hzc l), mul_add, mul_add,
      ← integral_const_mul, ← integral_const_mul,
      show (z k * (γ : ℂ) + ∫ t : ℝ≥0, z k * (((t : ℝ) : ℂ) - z k)⁻¹ ∂ν) -
          (conj (z l) * (γ : ℂ) + ∫ t : ℝ≥0, conj (z l) * (((t : ℝ) : ℂ) - conj (z l))⁻¹ ∂ν) =
        (z k - conj (z l)) * (γ : ℂ) + ∫ t : ℝ≥0, (z k * (((t : ℝ) : ℂ) - z k)⁻¹ -
          conj (z l) * (((t : ℝ) : ℂ) - conj (z l))⁻¹) ∂ν by
        rw [integral_sub ((integrable_sub_inv_of_mem_extNonnegReals hrep.integrable_weight
          (hze k)).const_mul _) ((integrable_sub_inv_of_mem_extNonnegReals
          hrep.integrable_weight (hzc l)).const_mul _)]; ring,
      add_div, mul_div_cancel_left₀ _ (sub_conj_ne_zero (hz k) (hz l)), ← integral_div]
    congr 1; exact integral_congr_ae (.of_forall fun t ↦ by
      field_simp [ofReal_sub_ne_zero_of_mem_extNonnegReals (hze k) t,
        ofReal_sub_ne_zero_of_mem_extNonnegReals (hzc l) t, sub_conj_ne_zero (hz k) (hz l)]; ring)
  have hint_p (k l : Fin n) :=
    integrable_kacKrein_pair hrep.integrable_weight (hz k) (hz l) (h k) (conj (h l))
  have hsum_eq :
      (∑ k : Fin n, ∑ l : Fin n, sectorialPickKernel β V (z k) (z l) * h k * conj (h l)) =
      (γ : ℂ) * ((∑ k : Fin n, h k) * conj (∑ l : Fin n, h l)) +
      (∫ t : ℝ≥0, (((t : ℝ) * normSq (∑ k : Fin n, h k / (((t : ℝ) : ℂ) - z k)) : ℝ) : ℂ) ∂ν) -
      ((Real.cot β : ℂ) * ((∑ k : Fin n, V (z k) * h k) * conj (∑ l : Fin n, V (z l) * h l))) := by
    rw [← double_sum_mul_conj (γ : ℂ) h,
      ← double_sum_mul_conj (Real.cot β : ℂ) (fun k ↦ V (z k) * h k),
      show ∫ t : ℝ≥0,
          (((t : ℝ) * normSq (∑ k : Fin n, h k / (((t : ℝ) : ℂ) - z k)) : ℝ) : ℂ) ∂ν =
        ∑ k : Fin n, ∑ l : Fin n, ∫ t : ℝ≥0, (((t : ℝ) : ℂ) /
          ((((t : ℝ) : ℂ) - z k) * (((t : ℝ) : ℂ) - conj (z l)))) * h k * conj (h l) ∂ν by
        simp_rw [fun k ↦ (integral_finsetSum Finset.univ fun l _ ↦ hint_p k l).symm]
        rw [← integral_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun l _ ↦ hint_p k l]
        exact integral_congr_ae (.of_forall fun t ↦ (double_sum_kacKrein_eq z h t).symm),
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun l _ ↦ by
      rw [sectorialPickKernel_apply, hker k l, hrep.isKacKreinStieltjes.1.map_conj (hz l).ne']
      simp only [sub_mul, add_mul, map_mul, ← integral_mul_const]; ring
  rw [hsum_eq, sub_re, add_re, mul_conj, mul_conj, ← ofReal_mul, ← ofReal_mul, ofReal_re,
    ofReal_re, integral_complex_ofReal, ofReal_re]

/-- The boundary sectorial subclass $\mathcal{S}^{\beta_1, \beta_2}$ of Kac–Krein Stieltjes
functions with $\lim_{x \to -\infty} \mathrm{Re}\,V(x) = \tan \beta_1$ and
$\lim_{x \to 0^-} \mathrm{Re}\,V(x) = \tan \beta_2$ (or $+\infty$ when $\beta_2 = \pi / 2$). -/
def IsBoundarySectorialStieltjes (β₁ β₂ : ℝ) (V : ℂ → ℂ) : Prop :=
  0 ≤ β₁ ∧ β₁ < Real.pi / 2 ∧ 0 < β₂ ∧ β₂ ≤ Real.pi / 2 ∧ β₁ ≤ β₂ ∧ IsKacKreinStieltjes V ∧
    Tendsto (fun x : ℝ ↦ (V (x : ℂ)).re) atBot (𝓝 (Real.tan β₁)) ∧
    if β₂ < Real.pi / 2 then Tendsto (fun x : ℝ ↦ (V (x : ℂ)).re) (𝓝[<] 0) (𝓝 (Real.tan β₂))
    else Tendsto (fun x : ℝ ↦ (V (x : ℂ)).re) (𝓝[<] 0) atTop

theorem isBoundarySectorialStieltjes_def (β₁ β₂ : ℝ) (V : ℂ → ℂ) :
    IsBoundarySectorialStieltjes β₁ β₂ V =
      (0 ≤ β₁ ∧ β₁ < Real.pi / 2 ∧ 0 < β₂ ∧ β₂ ≤ Real.pi / 2 ∧ β₁ ≤ β₂ ∧
        IsKacKreinStieltjes V ∧ Tendsto (fun x : ℝ ↦ (V (x : ℂ)).re) atBot (𝓝 (Real.tan β₁)) ∧
        if β₂ < Real.pi / 2 then Tendsto (fun x : ℝ ↦ (V (x : ℂ)).re) (𝓝[<] 0) (𝓝 (Real.tan β₂))
        else Tendsto (fun x : ℝ ↦ (V (x : ℂ)).re) (𝓝[<] 0) atTop) := by rfl

@[simp, grind =] theorem isBoundarySectorialStieltjes_iff {β₁ β₂ : ℝ} {V : ℂ → ℂ} :
    IsBoundarySectorialStieltjes β₁ β₂ V ↔
      0 ≤ β₁ ∧ β₁ < Real.pi / 2 ∧ 0 < β₂ ∧ β₂ ≤ Real.pi / 2 ∧ β₁ ≤ β₂ ∧
        IsKacKreinStieltjes V ∧ Tendsto (fun x : ℝ ↦ (V (x : ℂ)).re) atBot (𝓝 (Real.tan β₁)) ∧
        if β₂ < Real.pi / 2 then Tendsto (fun x : ℝ ↦ (V (x : ℂ)).re) (𝓝[<] 0) (𝓝 (Real.tan β₂))
        else Tendsto (fun x : ℝ ↦ (V (x : ℂ)).re) (𝓝[<] 0) atTop := Iff.rfl

private lemma tendsto_integral_sub_inv_nhdsLT_zero {ν : Measure ℝ≥0}
    (hν0 : ν {0} = 0) (hint : Integrable (fun t : ℝ≥0 ↦ ((t : ℝ))⁻¹) ν) :
    Tendsto (fun x : ℝ ↦ ∫ t : ℝ≥0, ((t : ℝ) - x)⁻¹ ∂ν) (𝓝[<] 0)
      (𝓝 (∫ t : ℝ≥0, ((t : ℝ))⁻¹ ∂ν)) := by
  have hae : ∀ᵐ t ∂ν, t ≠ 0 := by simpa [ae_iff] using hν0
  refine tendsto_integral_filter_of_dominated_convergence (fun t : ℝ≥0 ↦ ((t : ℝ))⁻¹) ?_ ?_ hint ?_
  · filter_upwards [self_mem_nhdsWithin] with x hx
    exact (Continuous.inv₀ (by fun_prop) fun (t : ℝ≥0) ↦
      (by linarith [t.coe_nonneg, mem_Iio.mp hx] : (t : ℝ) - x ≠ 0)).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with x hx; filter_upwards [hae] with t ht
    rw [Real.norm_of_nonneg (inv_nonneg.mpr
      (by linarith [t.coe_nonneg, mem_Iio.mp hx] : (0 : ℝ) ≤ (t : ℝ) - x))]
    exact inv_anti₀ (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ht)) (by linarith [mem_Iio.mp hx])
  · filter_upwards [hae] with t ht
    exact (((continuous_const.sub continuous_id).tendsto' 0 (t : ℝ) (sub_zero _)).mono_left
      nhdsWithin_le_nhds).inv₀ (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ht)).ne'

/-- **Measure characterization of `S^{β₁, β₂}` (`β₂ < π / 2`).** -/
theorem RepresentsKacKreinStieltjes.isBoundarySectorialStieltjes_iff {γ : ℝ} {ν : Measure ℝ≥0}
    {V : ℂ → ℂ} (hrep : RepresentsKacKreinStieltjes γ ν V) {β₁ β₂ : ℝ}
    (hβ₁0 : 0 ≤ β₁) (hβ₂0 : 0 < β₂) (hβ₂pi : β₂ < Real.pi / 2) (h12 : β₁ ≤ β₂) :
    IsBoundarySectorialStieltjes β₁ β₂ V ↔
      γ = Real.tan β₁ ∧ ν {0} = 0 ∧ Integrable (fun t : ℝ≥0 ↦ ((t : ℝ))⁻¹) ν ∧
        Real.tan β₂ = γ + ∫ t : ℝ≥0, ((t : ℝ))⁻¹ ∂ν := by
  have hlim (hν0 : ν {0} = 0) (hint : Integrable (fun t : ℝ≥0 ↦ ((t : ℝ))⁻¹) ν) :
      Tendsto (fun x : ℝ ↦ (V (x : ℂ)).re) (𝓝[<] 0) (𝓝 (γ + ∫ t : ℝ≥0, ((t : ℝ))⁻¹ ∂ν)) :=
    ((tendsto_integral_sub_inv_nhdsLT_zero hν0 hint).const_add γ).congr'
      (eventually_nhdsWithin_of_forall fun x hx ↦ (hrep.re_ofReal_eq hx).symm)
  constructor
  · rintro ⟨-, -, -, -, -, -, hbot, hzero⟩; rw [ite_eq_left hβ₂pi] at hzero
    have hneg_lim : Tendsto (fun s : ℝ ↦ ∫ t : ℝ≥0, (s + (t : ℝ))⁻¹ ∂ν) (𝓝[>] 0)
        (𝓝 (Real.tan β₂ - γ)) := by
      refine ((hzero.comp (tendsto_nhdsWithin_iff.mpr
        ⟨by simpa using (continuous_neg.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds,
          eventually_nhdsWithin_of_forall fun _ hs ↦ neg_lt_zero.mpr hs⟩)).sub_const γ).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      rw [Function.comp_apply, hrep.re_ofReal_eq (neg_lt_zero.mpr hs), add_sub_cancel_left]
      exact integral_congr_ae (.of_forall fun _ ↦ by ring_nf)
    have hlt_top : (∫⁻ t : ℝ≥0, (t : ℝ≥0∞)⁻¹ ∂ν) ≠ ⊤ :=
      ((lintegral_inv_le_of_eventually_integral_inv_add_le hrep.integrable_weight hneg_lim
        (.of_forall fun _ ↦ le_rfl)).trans_lt ENNReal.ofReal_lt_top).ne
    have hmeas : AEMeasurable (fun t : ℝ≥0 ↦ (t : ℝ≥0∞)⁻¹) ν := by fun_prop
    have hν0 : ν {0} = 0 := by simpa [ae_iff] using (ae_lt_top' hmeas hlt_top).mono fun t ht ↦
      (by simpa [pos_iff_ne_zero] using ht : t ≠ 0)
    have hint : Integrable (fun t : ℝ≥0 ↦ ((t : ℝ))⁻¹) ν := by
      simpa [ENNReal.toReal_inv] using integrable_toReal_of_lintegral_ne_top hmeas hlt_top
    exact ⟨tendsto_nhds_unique hrep.tendsto_re_atBot hbot, hν0, hint,
      tendsto_nhds_unique' (nhdsLT_neBot (0 : ℝ)) hzero (hlim hν0 hint)⟩
  · rintro ⟨hγ, hν0, hint, htan2⟩
    exact ⟨hβ₁0, lt_of_le_of_lt h12 hβ₂pi, hβ₂0, hβ₂pi.le, h12, hrep.isKacKreinStieltjes,
      by simpa [hγ] using hrep.tendsto_re_atBot,
      by rw [ite_eq_left hβ₂pi, htan2]; exact hlim hν0 hint⟩

private lemma cot_eq_inv_tan (θ : ℝ) : Real.cot θ = (Real.tan θ)⁻¹ := by
  rw [Real.cot_eq_cos_div_sin, Real.tan_eq_sin_div_cos, inv_div]

/-- **Sharp Cauchy–Schwarz sectorial inclusion (`S^{β₁, β₂} ⊆ S^{β₂}` for `β₂ < π / 2`).** -/
theorem IsBoundarySectorialStieltjes.isSectorialStieltjes {β₁ β₂ : ℝ} {V : ℂ → ℂ}
    (hB : IsBoundarySectorialStieltjes β₁ β₂ V) (hβ₂pi : β₂ < Real.pi / 2) :
    IsSectorialStieltjes β₂ V := by
  have hB' := hB; obtain ⟨hβ₁0, -, hβ₂0, -, h12, hKK, -, -⟩ := hB
  obtain ⟨γ, ν, hrep⟩ := isKacKreinStieltjes_iff_exists_representsKacKreinStieltjes.mp hKK
  obtain ⟨_, hν0, hint_inv, htan2⟩ :=
    (hrep.isBoundarySectorialStieltjes_iff hβ₁0 hβ₂0 hβ₂pi h12).mp hB'
  refine ⟨⟨hβ₂0, hβ₂pi⟩, hKK, fun n z hz h ↦ ?_⟩
  rw [hrep.sectorialPick_quadratic_eq β₂ z hz h]
  have hze k := mem_extNonnegReals_of_im_ne_zero (hz k).ne'
  set S : ℂ := ∑ k : Fin n, h k
  set g : ℝ≥0 → ℂ := fun t ↦ ∑ k : Fin n, h k / (((t : ℝ) : ℂ) - z k)
  have hint_k (k : Fin n) : Integrable (fun t : ℝ≥0 ↦ h k / (((t : ℝ) : ℂ) - z k)) ν :=
    ((integrable_sub_inv_of_mem_extNonnegReals hrep.integrable_weight (hze k)).mul_const
      (h k)).congr (.of_forall fun _ ↦ by ring)
  have hsumV : (∑ k : Fin n, V (z k) * h k) = (γ : ℂ) * S + ∫ t : ℝ≥0, g t ∂ν := by
    have hterm k : V (z k) * h k = (γ : ℂ) * h k + ∫ t : ℝ≥0, h k / (((t : ℝ) : ℂ) - z k) ∂ν := by
      rw [hrep.eq_add_integral (hze k), add_mul, ← integral_mul_const]
      congr 1; exact integral_congr_ae (.of_forall fun _ ↦ by ring)
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]; congr 1
    exact (integral_finsetSum Finset.univ fun k _ ↦ hint_k k).symm
  have hint_g : Integrable g ν := integrable_finsetSum Finset.univ fun k _ ↦ hint_k k
  have hint_t_g : Integrable (fun t : ℝ≥0 ↦ (t : ℝ) * normSq (g t)) ν :=
    (integrable_finsetSum Finset.univ fun k _ ↦ integrable_finsetSum Finset.univ fun l _ ↦
      (integrable_kacKrein_pair hrep.integrable_weight (hz k) (hz l) (h k) (conj (h l))).re).congr
      (.of_forall fun t ↦ by
        simpa [re_sum, RCLike.re_to_complex] using
          congrArg Complex.re (double_sum_kacKrein_eq z h t))
  set I0 : ℝ := ∫ t : ℝ≥0, ((t : ℝ))⁻¹ ∂ν; set I1 : ℝ := ∫ t : ℝ≥0, (t : ℝ) * normSq (g t) ∂ν
  set G : ℝ := ∫ t : ℝ≥0, ‖g t‖ ∂ν
  have hI0_nn : 0 ≤ I0 := integral_nonneg fun _ ↦ by positivity
  have hquad (r : ℝ) : 0 ≤ I0 * r ^ 2 - 2 * G * r + I1 := by
    have hnn : ∀ᵐ t : ℝ≥0 ∂ν, 0 ≤ r ^ 2 * ((t : ℝ))⁻¹ - 2 * r * ‖g t‖ + (t : ℝ) * normSq (g t) :=
      (by simpa [ae_iff] using hν0 : ∀ᵐ t ∂ν, t ≠ 0).mono fun t ht ↦ by
        have htpos : (0 : ℝ) < (t : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ht)
        have hexp : (r / Real.sqrt (t : ℝ) - Real.sqrt (t : ℝ) * ‖g t‖) ^ 2 =
            r ^ 2 * ((t : ℝ))⁻¹ - 2 * r * ‖g t‖ + (t : ℝ) * normSq (g t) := by
          rw [normSq_eq_norm_sq]; field_simp [(Real.sqrt_pos.mpr htpos).ne']
          rw [Real.sq_sqrt htpos.le]; ring
        linarith [sq_nonneg (r / Real.sqrt (t : ℝ) - Real.sqrt (t : ℝ) * ‖g t‖)]
    have h1 := hint_inv.const_mul (r ^ 2); have h2 := hint_g.norm.const_mul (2 * r)
    have hadd := integral_add (h1.sub h2) hint_t_g; have hsub := integral_sub h1 h2
    simp only [Pi.sub_apply, integral_const_mul] at hadd hsub
    linarith [integral_nonneg_of_ae hnn]
  have hCS_int : G ^ 2 ≤ I0 * I1 := by
    rcases hI0_nn.eq_or_lt with hI0_0 | hI0_pos
    · by_cases hG0 : G = 0
      · rw [hG0, ← hI0_0]; norm_num
      · have h1 := hquad ((I1 + 1) / G); rw [← hI0_0, zero_mul, zero_sub] at h1
        have h2 : 2 * G * ((I1 + 1) / G) = 2 * (I1 + 1) := by field_simp [hG0]
        linarith [integral_nonneg (μ := ν) fun t ↦ mul_nonneg t.coe_nonneg (normSq_nonneg (g t))]
    · have h1 := hquad (G / I0)
      rw [show I0 * (G / I0) ^ 2 - 2 * G * (G / I0) + I1 = (I0 * I1 - G ^ 2) / I0 by
        field_simp [hI0_pos.ne']; ring] at h1
      linarith [(div_nonneg_iff.mp h1).elim (·.1) fun h ↦ absurd h.2 (not_le.mpr hI0_pos)]
  have hnormV : ‖∑ k : Fin n, V (z k) * h k‖ ≤ γ * ‖S‖ + G := hsumV ▸ (norm_add_le _ _).trans (by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hrep.nonneg_const]
    linarith [norm_integral_le_integral_norm (μ := ν) g])
  rw [cot_eq_inv_tan, sub_nonneg, inv_mul_le_iff₀ (Real.tan_pos_of_pos_of_lt_pi_div_two hβ₂0 hβ₂pi),
    normSq_eq_norm_sq, normSq_eq_norm_sq, htan2]
  exact (pow_le_pow_left₀ (norm_nonneg _) hnormV 2).trans
    (by nlinarith [hrep.nonneg_const, hCS_int, hquad ‖S‖])

/-- **Minimal-angle sharpness converse.** If `V ∈ S^{β₁, β₂}` (`0 < β₂ ≤ π/2`) and
`V ∈ S^β` (`β ∈ (0, π/2)`), then `β₂ ≤ β`. -/
theorem IsBoundarySectorialStieltjes.le_of_isSectorialStieltjes {β₁ β₂ β : ℝ} {V : ℂ → ℂ}
    (hB : IsBoundarySectorialStieltjes β₁ β₂ V) (hS : IsSectorialStieltjes β V) : β₂ ≤ β := by
  obtain ⟨-, -, -, -, -, hKK, -, hzero⟩ := hB; obtain ⟨⟨hβ0, hβpi⟩, -, hpick⟩ := hS
  have htan_pos : 0 < Real.tan β := Real.tan_pos_of_pos_of_lt_pi_div_two hβ0 hβpi
  have hcot_pos : 0 < Real.cot β := cot_eq_inv_tan β ▸ inv_pos.mpr htan_pos
  have hle_tan (x : ℝ) (hx : x < 0) : (V (x : ℂ)).re ≤ Real.tan β := by
    have hxy (y : ℝ) (hy : 0 < y) :
        Real.cot β * ((V ((x : ℂ) + (y : ℂ) * I)).re) ^ 2 ≤ (V ((x : ℂ) + (y : ℂ) * I)).re := by
      set w : ℂ := (x : ℂ) + (y : ℂ) * I; have hwim : 0 < w.im := by simp [w, hy]
      have h1 := hpick 1 (fun _ ↦ w) (fun _ ↦ hwim) (fun _ ↦ 1)
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, mul_one, map_one,
        sectorialPickKernel_apply, hKK.1.map_conj hwim.ne'] at h1
      rw [show (w * V w - conj w * conj (V w)) / (w - conj w) = (((w * V w).im / w.im : ℝ) : ℂ) by
            rw [← map_mul, sub_conj, sub_conj, ofReal_mul, ofReal_mul, ofReal_ofNat, mul_assoc,
              mul_assoc, mul_div_mul_left _ _ two_ne_zero, mul_div_mul_right _ _ I_ne_zero,
              ofReal_div],
        sub_re, ofReal_re, mul_assoc, re_ofReal_mul, mul_comm (conj (V w)), mul_conj, ofReal_re,
        show (w * V w).im / w.im = (V w).re + (x / y) * (V w).im by
          rw [mul_im, show w.re = x by simp [w], show w.im = y by simp [w]]
          field_simp [hy.ne']; ring] at h1
      have hneg := mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg hx.le hy.le)
        (hKK.1.im_nonneg hwim)
      nlinarith [mul_le_mul_of_nonneg_left
        (show ((V w).re) ^ 2 ≤ normSq (V w) by rw [normSq_apply]; nlinarith [sq_nonneg (V w).im])
        hcot_pos.le]
    have hlim_re := (Complex.continuous_re.tendsto _).comp
      ((hKK.2.1.continuousOn.continuousAt (isOpen_extNonnegReals.mem_nhds
        (ofReal_mem_extNonnegReals_of_neg hx))).tendsto.comp (tendsto_add_ofReal_mul_I x))
    have hquad : Real.cot β * ((V (x : ℂ)).re) ^ 2 ≤ (V (x : ℂ)).re :=
      le_of_tendsto_of_tendsto ((hlim_re.pow 2).const_mul (Real.cot β)) hlim_re
        (eventually_nhdsWithin_of_forall hxy)
    rcases le_or_gt (V (x : ℂ)).re 0 with hle0 | hpos_re
    · exact hle0.trans htan_pos.le
    · rw [cot_eq_inv_tan] at hquad
      exact ((inv_mul_le_iff₀ htan_pos).mp (le_of_mul_le_mul_left
        (by nlinarith : (V (x : ℂ)).re * ((Real.tan β)⁻¹ * (V (x : ℂ)).re) ≤ (V (x : ℂ)).re * 1)
        hpos_re)).trans_eq (mul_one _)
  split_ifs at hzero with hlt
  · have htan_le := le_of_tendsto hzero (eventually_nhdsWithin_of_forall hle_tan)
    by_contra hgt; push Not at hgt
    linarith [Real.strictMonoOn_tan ⟨by linarith, hβpi⟩ ⟨by linarith, hlt⟩ hgt]
  · have hmem : ∀ᶠ x : ℝ in 𝓝[<] 0, x < 0 := self_mem_nhdsWithin
    obtain ⟨x, hx, hxgt⟩ := (hmem.and (hzero.eventually (eventually_gt_atTop (Real.tan β)))).exists
    linarith [hle_tan x hx]

/-- **Shifted-angle arctan corollary.** If `V ∈ S^{β₁, β₂}` with `β₂ < π / 2`, then for
`β = arctan (tan β₂ + 2 √(tan β₁ (tan β₂ - tan β₁)))` we have `β₂ ≤ β`, `β ∈ (0, π / 2)`, and
`V ∈ S^β`. -/
theorem IsBoundarySectorialStieltjes.isSectorialStieltjes_arctan_add {β₁ β₂ : ℝ} {V : ℂ → ℂ}
    (hB : IsBoundarySectorialStieltjes β₁ β₂ V) (hβ₂pi : β₂ < Real.pi / 2) :
    let β := Real.arctan (Real.tan β₂ + 2 * Real.sqrt (Real.tan β₁ * (Real.tan β₂ - Real.tan β₁)))
    β₂ ≤ β ∧ β ∈ Ioo 0 (Real.pi / 2) ∧ IsSectorialStieltjes β V := by
  have hS := hB.isSectorialStieltjes hβ₂pi; obtain ⟨-, -, hβ₂0, -, -, -, -, -⟩ := hB
  set t := Real.tan β₂ + 2 * Real.sqrt (Real.tan β₁ * (Real.tan β₂ - Real.tan β₁))
  have hle : β₂ ≤ Real.arctan t := Real.arctan_tan (by linarith) hβ₂pi ▸ Real.arctan_mono (by
    linarith [show 0 ≤ 2 * Real.sqrt (Real.tan β₁ * (Real.tan β₂ - Real.tan β₁)) by positivity])
  exact ⟨hle, ⟨lt_of_lt_of_le hβ₂0 hle, Real.arctan_lt_pi_div_two t⟩,
    hS.mono hle (Real.arctan_lt_pi_div_two t)⟩

/-! ### Section 5: Concrete `[Nontrivial]` Witnesses -/

/-- The point-mass transform `z ↦ (1 - z)⁻¹` is represented by `(0, Measure.dirac 1)`. -/
theorem representsKacKreinStieltjes_inv_one_sub :
    RepresentsKacKreinStieltjes 0 (Measure.dirac (1 : ℝ≥0)) (fun z : ℂ ↦ (1 - z)⁻¹) :=
  ⟨le_rfl, integrable_dirac (by simp), fun _ _ ↦ by simp⟩

/-- The point-mass transform `z ↦ (1 - z)⁻¹` belongs to `S^{0, π / 4}`. -/
theorem isBoundarySectorialStieltjes_inv_one_sub :
    IsBoundarySectorialStieltjes 0 (Real.pi / 4) (fun z : ℂ ↦ (1 - z)⁻¹) := by
  rw [representsKacKreinStieltjes_inv_one_sub.isBoundarySectorialStieltjes_iff le_rfl
    (by positivity) (by linarith [Real.pi_pos]) (by positivity)]
  exact ⟨by simp, by simp, integrable_dirac (by simp), by simp [Real.tan_pi_div_four]⟩

/-- The point-mass transform `z ↦ (1 - z)⁻¹` belongs to `S^{π / 4}`. -/
theorem isSectorialStieltjes_inv_one_sub :
    IsSectorialStieltjes (Real.pi / 4) (fun z : ℂ ↦ (1 - z)⁻¹) :=
  isBoundarySectorialStieltjes_inv_one_sub.isSectorialStieltjes (by linarith [Real.pi_pos])

/-- The point-mass transform `z ↦ (1 - z)⁻¹` does not belong to `S₀(R)`. -/
theorem not_isUnboundedStieltjes_inv_one_sub : ¬ IsUnboundedStieltjes (fun z : ℂ ↦ (1 - z)⁻¹) := by
  rintro ⟨_, _, hrep, htop⟩
  obtain ⟨-, rfl⟩ := representsKacKreinStieltjes_inv_one_sub.unique hrep; simp at htop

/-- Non-vacuity witness for `S₀(R) ∩ S^{0, arctan 4} ∩ S^{arctan 4}` via `t ↦ t^(-1/4)` on
`[1, ∞)`. -/
theorem exists_isUnboundedStieltjes_and_isBoundarySectorialStieltjes :
    ∃ V : ℂ → ℂ, IsUnboundedStieltjes V ∧ IsBoundarySectorialStieltjes 0 (Real.arctan 4) V ∧
      IsSectorialStieltjes (Real.arctan 4) V := by
  let μR : Measure ℝ := (volume.restrict (Ici (1 : ℝ))).withDensity
    (fun x : ℝ ↦ ENNReal.ofReal (x ^ (-(1 / 4 : ℝ))))
  let ν : Measure ℝ≥0 := μR.map Real.toNNReal
  let V : ℂ → ℂ := fun z ↦ ∫ t : ℝ≥0, (((t : ℝ) : ℂ) - z)⁻¹ ∂ν
  have hd : Measurable (fun x : ℝ ↦ ENNReal.ofReal (x ^ (-(1 / 4 : ℝ)))) := by fun_prop
  have hν_top : ν univ = ⊤ := by
    rw [Measure.map_apply (by fun_prop) MeasurableSet.univ, preimage_univ,
      withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]; by_contra hne
    exact (by rw [integrableOn_Ioi_rpow_iff (by norm_num : (0 : ℝ) < 1)]; norm_num :
      ¬ IntegrableOn (fun x : ℝ ↦ x ^ (-(1 / 4 : ℝ))) (Ioi (1 : ℝ)))
      (IntegrableOn.mono_set (t := Ici (1 : ℝ)) ⟨by fun_prop, (hasFiniteIntegral_iff_ofReal
        (ae_restrict_of_forall_mem measurableSet_Ici fun x hx ↦
          Real.rpow_nonneg (by linarith [mem_Ici.mp hx]) _)).mpr (lt_top_iff_ne_top.mpr hne)⟩
        Ioi_subset_Ici_self)
  have hν0 : ν {0} = 0 := by
    rw [Measure.map_apply (by fun_prop) (measurableSet_singleton 0),
      withDensity_apply _ ((measurableSet_singleton 0).preimage (by fun_prop)),
      Measure.restrict_restrict ((measurableSet_singleton 0).preimage (by fun_prop)),
      show Real.toNNReal ⁻¹' {0} ∩ Ici (1 : ℝ) = ∅ by
        ext x; simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, Real.toNNReal_eq_zero,
          mem_Ici, mem_empty_iff_false, iff_false, not_and, not_le]; intro hx; linarith,
      Measure.restrict_empty, lintegral_zero_measure]
  have hpow {x : ℝ} (hx : 0 < x) :
      (ENNReal.ofReal (x ^ (-(1 / 4 : ℝ)))).toReal • ((Real.toNNReal x : ℝ))⁻¹ =
        x ^ (-(5 / 4 : ℝ)) := by
    simp only [Real.coe_toNNReal _ hx.le, smul_eq_mul,
      ENNReal.toReal_ofReal (Real.rpow_nonneg hx.le _)]
    rw [← Real.rpow_neg_one x, ← Real.rpow_add hx]; norm_num
  have hinv_int : Integrable (fun t : ℝ≥0 ↦ ((t : ℝ))⁻¹) ν := by
    rw [integrable_map_measure (by fun_prop) (by fun_prop),
      integrable_withDensity_iff_integrable_smul₀' hd.aemeasurable
        (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    exact (by
      rw [IntegrableOn, ← Measure.restrict_congr_set Ioi_ae_eq_Ici]
      exact (integrableOn_Ioi_rpow_iff (by norm_num : (0 : ℝ) < 1)).mpr (by norm_num) :
      IntegrableOn (fun x : ℝ ↦ x ^ (-(5 / 4 : ℝ))) (Ici (1 : ℝ))).congr_fun
      (fun _ hx ↦ (hpow (lt_of_lt_of_le one_pos hx)).symm) measurableSet_Ici
  have hinv_val : ∫ t : ℝ≥0, ((t : ℝ))⁻¹ ∂ν = 4 := by
    rw [integral_map (by fun_prop) (by fun_prop), integral_withDensity_eq_integral_toReal_smul hd
        (.of_forall fun _ ↦ ENNReal.ofReal_lt_top), MeasureTheory.integral_Ici_eq_integral_Ioi,
      setIntegral_congr_fun measurableSet_Ioi fun _ hx ↦ hpow (lt_trans one_pos hx),
      integral_Ioi_rpow_of_lt (by norm_num : (-(5 / 4 : ℝ)) < -1) (by norm_num : (0 : ℝ) < 1)]
    norm_num
  have hwt : Integrable stieltjesWeight ν := hinv_int.mono'
    measurable_stieltjesWeight.aestronglyMeasurable
    ((by simpa [ae_iff] using hν0 : ∀ᵐ t ∂ν, t ≠ 0).mono fun t ht ↦ by
      rw [stieltjesWeight_apply, Real.norm_of_nonneg (by positivity)]
      exact inv_anti₀ (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ht)) (by linarith))
  have hrep : RepresentsKacKreinStieltjes 0 ν V := ⟨le_rfl, hwt, fun _ _ ↦ by simp [V]⟩
  have hB : IsBoundarySectorialStieltjes 0 (Real.arctan 4) V := by
    rw [hrep.isBoundarySectorialStieltjes_iff le_rfl (Real.arctan_pos.mpr (by norm_num))
      (Real.arctan_lt_pi_div_two 4) (Real.arctan_nonneg.mpr (by norm_num))]
    exact ⟨by simp, hν0, hinv_int, by rw [Real.tan_arctan, zero_add, hinv_val]⟩
  exact ⟨V, ⟨0, ν, hrep, hν_top⟩, hB, hB.isSectorialStieltjes (Real.arctan_lt_pi_div_two 4)⟩
end TauCeti
end
