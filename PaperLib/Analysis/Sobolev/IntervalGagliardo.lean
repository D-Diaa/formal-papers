module

public import PaperLib.Analysis.Sobolev.IntervalEmbedding
public import TauCeti.Analysis.Sobolev.W1p.Zero

import Mathlib.Analysis.Calculus.Deriv.Pi
import TauCeti.Analysis.Sobolev.W1p.Interval.AbsolutelyContinuous
import TauCeti.Analysis.Sobolev.W1p.Interval.Trace
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# One-Dimensional Gagliardo–Nirenberg Multiplicative Interpolation Inequalities

Explicit-constant one-dimensional Gagliardo–Nirenberg multiplicative interpolation inequalities on
bounded intervals `(a, b) ⊂ ℝ` (`a < b`) in scalar, zero-boundary (`W^{1,2}_0`), vector-valued, and
classical `C¹` forms, together with a concrete zero-boundary witness on `(-1, 1)` and a
counterexample showing that the length-free `√2` gradient bound fails outside `W^{1,2}_0`. All
results hold under standard Lean axioms.

## Main declarations

* `MeasureTheory.gagliardoIntervalConst`, `MeasureTheory.gagliardoIntervalConst_def`,
  `MeasureTheory.gagliardoIntervalConst_nonneg`, `MeasureTheory.gagliardoIntervalConst_pos`,
  `MeasureTheory.gagliardoIntervalConst_sq`, `MeasureTheory.gagliardoIntervalConst_anti`,
  `MeasureTheory.gagliardoIntervalConst_le_of_le`,
  `MeasureTheory.gagliardoIntervalConst_of_half_le`:
  explicit Gagliardo–Nirenberg constant `√(√2 * max (1 / L) 2)`.
* `TauCeti.W1p.abs_intervalRepresentativeL_le_gagliardo`,
  `TauCeti.W1p.abs_intervalRepresentativeL_le_gagliardo_rpow`,
  `TauCeti.W1p.norm_intervalRepresentativeL_le_gagliardo`,
  `TauCeti.W1p.norm_intervalRepresentativeL_le_gagliardo_rpow`: scalar `H¹(a, b) ↪ C([a, b])`
  multiplicative interpolation bounds `‖u‖_{L^∞} ≤ C_GN(b - a) ‖u‖_{L^2}^{1/2} ‖u‖_{H^1}^{1/2}`.
* `TauCeti.W1p.abs_intervalRepresentativeL_le_sqrt_two_mul_of_mem_w1p0`,
  `TauCeti.W1p.norm_intervalRepresentativeL_le_sqrt_two_mul_of_mem_w1p0`: sharp length-independent
  bound `‖u‖_{L^∞} ≤ √2 ‖u‖_{L^2}^{1/2} ‖u'‖_{L^2}^{1/2}` on `w1p0Submodule`.
* `TauCeti.W1p.vecL2NormSq`, `TauCeti.W1p.vecL2Norm`,
  `TauCeti.W1p.sum_intervalRepresentativeL_sq_le_gagliardo_sq`,
  `TauCeti.W1p.abs_intervalRepresentativeL_apply_le_gagliardo`,
  `TauCeti.W1p.norm_intervalRepresentativeL_pi_le_gagliardo`: vector-valued `ℓ²` and `ℓ^∞`
  Gagliardo–Nirenberg bounds on `(a, b)`.
* `MeasureTheory.abs_le_gagliardo_of_hasDerivAt`, `MeasureTheory.abs_le_gagliardo_of_contDiffOn`,
  `MeasureTheory.sum_sq_le_gagliardo_sq_of_hasDerivAt`,
  `MeasureTheory.norm_le_gagliardo_of_hasDerivAt`,
  `MeasureTheory.norm_le_gagliardo_of_contDiffOn`: classical `HasDerivAt` and `C¹` wrappers on
  `[a, b]`.
* `MeasureTheory.exists_unitSymmetricQuadW1p`, `MeasureTheory.unitSymmetricQuadW1p0`,
  `MeasureTheory.intervalRepresentativeL_unitSymmetricQuadW1p0`,
  `MeasureTheory.unitSymmetricQuadW1p0_mem`, `MeasureTheory.abs_unitSymmetricQuadW1p0_zero`,
  `MeasureTheory.not_sqrt_two_bound_outside_w1p0`: concrete `W^{1,2}_0(-1, 1)` witness and
  necessity of vanishing boundary traces for the length-independent `√2` gradient bound.
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace Interval Topology

local instance instIsFiniteMeasureRestrictOpensIoo {a b : ℝ} :
    IsFiniteMeasure (volume.restrict ((⟨Ioo a b, isOpen_Ioo⟩ : Opens ℝ) : Set ℝ)) :=
  ⟨by simp⟩

namespace MeasureTheory

/-! ### 1. Explicit One-Dimensional Gagliardo–Nirenberg Constant -/

section GagliardoConst

/-- The explicit constant `√(√2 * max (1 / L) 2)` governing the 1D Gagliardo–Nirenberg
multiplicative interpolation inequality on an interval of length `L > 0`. -/
def gagliardoIntervalConst (L : ℝ) : ℝ := Real.sqrt (Real.sqrt 2 * max (1 / L) 2)

/-- Unfolding identity for `MeasureTheory.gagliardoIntervalConst`. -/
theorem gagliardoIntervalConst_def (L : ℝ) :
    gagliardoIntervalConst L = Real.sqrt (Real.sqrt 2 * max (1 / L) 2) := by
  exact Eq.refl _

/-- `MeasureTheory.gagliardoIntervalConst L` is nonnegative for every `L : ℝ`. -/
theorem gagliardoIntervalConst_nonneg (L : ℝ) : 0 ≤ gagliardoIntervalConst L :=
  Real.sqrt_nonneg _

/-- `MeasureTheory.gagliardoIntervalConst L` is strictly positive for every `L : ℝ`. -/
theorem gagliardoIntervalConst_pos (L : ℝ) : 0 < gagliardoIntervalConst L := by
  rw [gagliardoIntervalConst_def, Real.sqrt_pos]
  exact mul_pos (Real.sqrt_pos.mpr zero_lt_two) (lt_of_lt_of_le zero_lt_two (le_max_right _ _))

/-- Squaring `MeasureTheory.gagliardoIntervalConst L` gives `√2 * max (1 / L) 2`. -/
theorem gagliardoIntervalConst_sq (L : ℝ) :
    gagliardoIntervalConst L ^ 2 = Real.sqrt 2 * max (1 / L) 2 :=
  Real.sq_sqrt (mul_nonneg (Real.sqrt_nonneg 2) (le_trans zero_le_two (le_max_right _ _)))

/-- `MeasureTheory.gagliardoIntervalConst` is antitone on `(0, ∞)`. -/
theorem gagliardoIntervalConst_anti : AntitoneOn gagliardoIntervalConst (Ioi 0) :=
  fun _ hL₁ _ _ hle ↦ Real.sqrt_le_sqrt
    (mul_le_mul_of_nonneg_left (max_le_max_right 2 (one_div_le_one_div_of_le hL₁ hle))
      (Real.sqrt_nonneg 2))

/-- Pointwise antitonicity of `MeasureTheory.gagliardoIntervalConst` on `(0, ∞)`. -/
theorem gagliardoIntervalConst_le_of_le {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hle : L₁ ≤ L₂) :
    gagliardoIntervalConst L₂ ≤ gagliardoIntervalConst L₁ :=
  gagliardoIntervalConst_anti hL₁ (lt_of_lt_of_le hL₁ hle) hle

/-- For intervals of length `L ≥ 1 / 2`, `MeasureTheory.gagliardoIntervalConst L = √(2 * √2)`. -/
theorem gagliardoIntervalConst_of_half_le {L : ℝ} (hL : 1 / 2 ≤ L) :
    gagliardoIntervalConst L = Real.sqrt (2 * Real.sqrt 2) := by
  have hdiv : 1 / L ≤ 2 := by
    rw [div_le_iff₀ (by linarith : 0 < L)]
    linarith
  rw [gagliardoIntervalConst_def, max_eq_right hdiv, mul_comm]

private lemma sq_le_gagliardoIntervalConst_sq_of_sub_sq_eq {a b : ℝ} (hab : a < b) {w g : ℝ → ℝ}
    (hw_cont : ContinuousOn w (Icc a b))
    (hg_sq_int : IntegrableOn (fun τ ↦ g τ ^ 2) (Ioo a b) volume)
    {t : ℝ}
    (hdiff : ∀ s ∈ Icc a b, w t ^ 2 - w s ^ 2 = 2 * ∫ τ in s..t, w τ * g τ)
    (hcs : ∀ s ∈ Icc a b, |∫ τ in s..t, w τ * g τ| ≤
      Real.sqrt (∫ τ in Ioo a b, w τ ^ 2) * Real.sqrt (∫ τ in Ioo a b, g τ ^ 2)) :
    w t ^ 2 ≤ gagliardoIntervalConst (b - a) ^ 2 *
      Real.sqrt (∫ τ in Ioo a b, w τ ^ 2) * Real.sqrt (∫ τ in Ioo a b, (w τ ^ 2 + g τ ^ 2)) := by
  have hw_sq_int : IntegrableOn (fun τ ↦ w τ ^ 2) (Ioo a b) volume :=
    (hw_cont.pow 2).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  set I_w := ∫ τ in Ioo a b, w τ ^ 2
  set I_g := ∫ τ in Ioo a b, g τ ^ 2
  set A := Real.sqrt I_w
  set B := Real.sqrt I_g
  set H := Real.sqrt (∫ τ in Ioo a b, (w τ ^ 2 + g τ ^ 2))
  have hIw_nn : 0 ≤ I_w := setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ sq_nonneg _
  have hIg_nn : 0 ≤ I_g := setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ sq_nonneg _
  have hA_nn : 0 ≤ A := Real.sqrt_nonneg _
  have hB_nn : 0 ≤ B := Real.sqrt_nonneg _
  have hH_nn : 0 ≤ H := Real.sqrt_nonneg _
  have hpt : ∀ s ∈ Icc a b, w t ^ 2 ≤ w s ^ 2 + 2 * A * B := fun s hs ↦ by
    linarith [hdiff s hs, le_abs_self (∫ τ in s..t, w τ * g τ), hcs s hs]
  have hfin : volume (Ioo a b) ≠ ⊤ := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top
  have hconst_AB : IntegrableOn (fun _ : ℝ ↦ 2 * A * B) (Ioo a b) volume :=
    integrableOn_const hfin
  have hint_avg := setIntegral_mono_on (integrableOn_const hfin) (hw_sq_int.add hconst_AB)
    measurableSet_Ioo (fun s hs ↦ hpt s (Ioo_subset_Icc_self hs))
  have hadd : ∫ x in Ioo a b, ((fun τ ↦ w τ ^ 2) + fun _ : ℝ ↦ 2 * A * B) x =
      (∫ x in Ioo a b, w x ^ 2) + ∫ x in Ioo a b, (2 * A * B) :=
    integral_add hw_sq_int hconst_AB
  rw [hadd, setIntegral_const, smul_eq_mul, setIntegral_const, smul_eq_mul,
    measureReal_def, Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.mpr hab.le)] at hint_avg
  have hba : 0 < b - a := sub_pos.mpr hab
  have hdiv : w t ^ 2 ≤ (1 / (b - a)) * A ^ 2 + 2 * A * B := by
    have hIw_eq : ∫ x in Ioo a b, w x ^ 2 = A ^ 2 := (Real.sq_sqrt hIw_nn).symm
    rw [hIw_eq] at hint_avg
    refine le_of_mul_le_mul_left ?_ hba
    have hid1 : (b - a) * ((1 / (b - a)) * A ^ 2 + 2 * A * B) = A ^ 2 + (b - a) * (2 * A * B) := by
      field_simp
    linarith
  set M := max (1 / (b - a)) 2
  have hM1 : (1 / (b - a)) * A ^ 2 + 2 * A * B ≤ M * (A ^ 2 + A * B) := by
    have h1 : (1 / (b - a)) * A ^ 2 ≤ M * A ^ 2 :=
      mul_le_mul_of_nonneg_right (le_max_left _ 2) (sq_nonneg A)
    have h2 : 2 * (A * B) ≤ M * (A * B) :=
      mul_le_mul_of_nonneg_right (le_max_right (1 / (b - a)) 2) (mul_nonneg hA_nn hB_nn)
    linarith
  have hH_sq : A ^ 2 + B ^ 2 = H ^ 2 := by
    have hsum_nn : 0 ≤ ∫ τ in Ioo a b, (w τ ^ 2 + g τ ^ 2) :=
      setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)
    dsimp only [H]
    rw [Real.sq_sqrt hIw_nn, Real.sq_sqrt hIg_nn, ← integral_add hw_sq_int hg_sq_int,
      Real.sq_sqrt hsum_nn]
  have hAB_le_H : A + B ≤ Real.sqrt 2 * H := by
    have hsq : (A + B) ^ 2 ≤ (Real.sqrt 2 * H) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt zero_le_two, ← hH_sq]
      nlinarith [sq_nonneg (A - B)]
    exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg 2) hH_nn)
  have hM_nn : 0 ≤ M := le_trans zero_le_two (le_max_right _ 2)
  have h2 : M * (A ^ 2 + A * B) ≤ M * (A * (Real.sqrt 2 * H)) := by
    refine mul_le_mul_of_nonneg_left ?_ hM_nn
    calc A ^ 2 + A * B = A * (A + B) := by ring
      _ ≤ A * (Real.sqrt 2 * H) := mul_le_mul_of_nonneg_left hAB_le_H hA_nn
  rw [gagliardoIntervalConst_sq (b - a)]
  calc w t ^ 2 ≤ (1 / (b - a)) * A ^ 2 + 2 * A * B := hdiv
    _ ≤ M * (A ^ 2 + A * B) := hM1
    _ ≤ M * (A * (Real.sqrt 2 * H)) := h2
    _ = Real.sqrt 2 * M * A * H := by ring

private lemma abs_intervalIntegral_mul_le_of_ae_eq {a b : ℝ}
    (s t : Icc a b) {w₁ w₂ : ℝ → ℝ} (f g : Lp ℝ 2 (volume.restrict (Ioo a b)))
    (hw₁ : f =ᵐ[volume.restrict (Ioo a b)] w₁)
    (hw₂ : g =ᵐ[volume.restrict (Ioo a b)] w₂) :
    |∫ τ in s.val..t.val, w₁ τ * w₂ τ| ≤ ‖f‖ * ‖g‖ := by
  have hsub_Ioc : uIoc s.val t.val ⊆ Ioc a b := fun τ hτ ↦
    ⟨lt_of_le_of_lt (le_min s.property.1 t.property.1) hτ.1,
      le_trans hτ.2 (max_le s.property.2 t.property.2)⟩
  let fAbs : Lp ℝ 2 (volume.restrict (Ioo a b)) := (Lp.memLp f).norm.toLp fun τ ↦ ‖f τ‖
  let gAbs : Lp ℝ 2 (volume.restrict (Ioo a b)) := (Lp.memLp g).norm.toLp fun τ ↦ ‖g τ‖
  have hfAbs_norm : ‖fAbs‖ = ‖f‖ := by
    rw [Lp.norm_toLp (f := fun τ ↦ ‖f τ‖) (hf := (Lp.memLp f).norm), eLpNorm_norm, ← Lp.norm_def]
    exact Lp.aestronglyMeasurable f
  have hgAbs_norm : ‖gAbs‖ = ‖g‖ := by
    rw [Lp.norm_toLp (f := fun τ ↦ ‖g τ‖) (hf := (Lp.memLp g).norm), eLpNorm_norm, ← Lp.norm_def]
    exact Lp.aestronglyMeasurable g
  have hinner_eq : ⟪fAbs, gAbs⟫_ℝ = ∫ τ in Ioo a b, |w₁ τ| * |w₂ τ| := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(Lp.memLp f).norm.coeFn_toLp, (Lp.memLp g).norm.coeFn_toLp, hw₁, hw₂]
      with τ hfτ hgτ hw₁τ hw₂τ
    rw [hfτ, hgτ, RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, Real.norm_eq_abs,
      hw₁τ, hw₂τ, mul_comm]
  have hprod_int : IntegrableOn (fun τ ↦ |w₁ τ| * |w₂ τ|) (Ioo a b) volume := by
    refine Integrable.congr (L2.integrable_inner fAbs gAbs) ?_
    filter_upwards [(Lp.memLp f).norm.coeFn_toLp, (Lp.memLp g).norm.coeFn_toLp, hw₁, hw₂]
      with τ hfτ hgτ hw₁τ hw₂τ
    rw [hfτ, hgτ, RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, Real.norm_eq_abs,
      hw₁τ, hw₂τ, mul_comm]
  have hprod_Ioc : IntegrableOn (fun τ ↦ |w₁ τ| * |w₂ τ|) (Ioc a b) volume := by
    rwa [integrableOn_Ioc_iff_integrableOn_Ioo]
  calc |∫ τ in s.val..t.val, w₁ τ * w₂ τ|
      = ‖∫ τ in s.val..t.val, w₁ τ * w₂ τ‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ τ in uIoc s.val t.val, ‖w₁ τ * w₂ τ‖ :=
          intervalIntegral.norm_integral_le_integral_norm_uIoc
    _ = ∫ τ in uIoc s.val t.val, |w₁ τ| * |w₂ τ| :=
          setIntegral_congr_fun measurableSet_uIoc fun τ _ ↦ by
            rw [Real.norm_eq_abs, abs_mul]
    _ ≤ ∫ τ in Ioc a b, |w₁ τ| * |w₂ τ| :=
          setIntegral_mono_set hprod_Ioc (Eventually.of_forall fun _ ↦ by positivity)
            (Eventually.of_forall fun _ hτ ↦ hsub_Ioc hτ)
    _ = ∫ τ in Ioo a b, |w₁ τ| * |w₂ τ| := integral_Ioc_eq_integral_Ioo
    _ = ⟪fAbs, gAbs⟫_ℝ := hinner_eq.symm
    _ ≤ ‖fAbs‖ * ‖gAbs‖ := real_inner_le_norm fAbs gAbs
    _ = ‖f‖ * ‖g‖ := by rw [hfAbs_norm, hgAbs_norm]

end GagliardoConst

end MeasureTheory

/-! ### 2. Scalar and Zero-Boundary Gagliardo–Nirenberg Inequalities on `(a, b)` -/

namespace TauCeti.W1p

open TauCeti

section WeakGagliardo

private lemma intervalRepresentativeL_sq_sub_sq {a b : ℝ} (hab : a < b)
    (u : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2) (s t : Icc a b) :
    intervalRepresentativeL hab u t ^ 2 - intervalRepresentativeL hab u s ^ 2 =
      2 * ∫ τ in s.val..t.val,
        intervalRepresentativeL hab u (projIcc a b hab.le τ) * gradient u τ := by
  let w : ℝ → ℝ := fun x ↦ intervalRepresentativeL hab u (projIcc a b hab.le x)
  have hw_ac := absolutelyContinuousOnInterval_intervalRepresentativeL hab u
  have hw_der := ae_hasDerivAt_intervalRepresentativeL hab u
  have hsub_uIcc : uIcc s.val t.val ⊆ uIcc a b := by
    rw [uIcc_of_le hab.le]; exact uIcc_subset_Icc s.property t.property
  have hsub_uIoc : uIoc s.val t.val ⊆ uIoc a b := by
    rw [uIoc_of_le hab.le]; exact fun τ hτ ↦
      ⟨lt_of_le_of_lt (le_min s.property.1 t.property.1) hτ.1,
        le_trans hτ.2 (max_le s.property.2 t.property.2)⟩
  have hw_der_st : ∀ᵐ τ, τ ∈ uIoc s.val t.val → HasDerivAt w (gradient u τ) τ :=
    hw_der.mono fun τ hτ hmem ↦ hτ (hsub_uIoc hmem)
  have hibp := AbsolutelyContinuousOnInterval.integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt
    (hw_ac.mono hsub_uIcc) (hw_ac.mono hsub_uIcc) hw_der_st hw_der_st
  rw [intervalIntegral.integral_congr (fun τ _ ↦ mul_comm (gradient u τ) (w τ))] at hibp
  have hts : intervalRepresentativeL hab u (projIcc a b hab.le t.val) =
      intervalRepresentativeL hab u t := by simp only [projIcc_of_mem hab.le t.property]
  have hss : intervalRepresentativeL hab u (projIcc a b hab.le s.val) =
      intervalRepresentativeL hab u s := by simp only [projIcc_of_mem hab.le s.property]
  rw [hts, hss] at hibp
  linarith

private lemma sq_intervalRepresentativeL_le_gagliardo_sq {a b : ℝ} (hab : a < b)
    (u : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2) (t : Icc a b) :
    intervalRepresentativeL hab u t ^ 2 ≤
      gagliardoIntervalConst (b - a) ^ 2 * ‖value u‖ * ‖u‖ := by
  let w : ℝ → ℝ := fun x ↦ intervalRepresentativeL hab u (projIcc a b hab.le x)
  have hw_cont : ContinuousOn w (Icc a b) :=
    ((intervalRepresentativeL hab u).continuous.comp continuous_projIcc).continuousOn
  have hg_sq_int : IntegrableOn (fun x ↦ gradient u x ^ 2) (Ioo a b) volume := by
    change Integrable (fun x ↦ gradient u x ^ 2) (volume.restrict (Ioo a b))
    simpa only [Opens.coe_mk, Real.norm_eq_abs, sq_abs] using
      (Lp.memLp (gradient u)).norm.integrable_sq
  have hdiff : ∀ s ∈ Icc a b, w t.val ^ 2 - w s ^ 2 = 2 * ∫ τ in s..t.val, w τ * gradient u τ :=
    fun s hs ↦ by
      simpa only [w, projIcc_of_mem hab.le t.property, projIcc_of_mem hab.le hs] using
        intervalRepresentativeL_sq_sub_sq hab u ⟨s, hs⟩ t
  have Iw_eq : ∫ τ in Ioo a b, w τ ^ 2 = ‖value u‖ ^ 2 := by
    rw [← integral_value_sq_eq_norm_value_sq u]
    refine integral_congr_ae ?_
    filter_upwards [value_ae_eq_intervalRepresentativeL hab u] with τ hτ
    rw [hτ]
  have Isum_eq : ∫ τ in Ioo a b, (w τ ^ 2 + gradient u τ ^ 2) = ‖u‖ ^ 2 := by
    rw [norm_sq_eq_setIntegral_Ioo u]
    refine integral_congr_ae ?_
    filter_upwards [value_ae_eq_intervalRepresentativeL hab u] with τ hτ
    rw [hτ]
  have hcs : ∀ s ∈ Icc a b, |∫ τ in s..t.val, w τ * gradient u τ| ≤
      Real.sqrt (∫ τ in Ioo a b, w τ ^ 2) * Real.sqrt (∫ τ in Ioo a b, gradient u τ ^ 2) := by
    intro s hs
    have h1 := MeasureTheory.abs_intervalIntegral_mul_le_of_ae_eq ⟨s, hs⟩ t (value u) (gradient u)
      (value_ae_eq_intervalRepresentativeL hab u) EventuallyEq.rfl
    have hgrad_eq : Real.sqrt (∫ τ in Ioo a b, gradient u τ ^ 2) = ‖gradient u‖ := by
      have hint_g : ∫ τ in Ioo a b, gradient u τ ^ 2 = ‖gradient u‖ ^ 2 := by
        rw [← integral_norm_gradient_sq_eq_norm_gradient_sq u]
        exact integral_congr_ae (Eventually.of_forall fun τ ↦ by simp [Real.norm_eq_abs, sq_abs])
      rw [hint_g, Real.sqrt_sq (norm_nonneg _)]
    rw [Iw_eq, Real.sqrt_sq (norm_nonneg _), hgrad_eq]
    exact h1
  have hsq := MeasureTheory.sq_le_gagliardoIntervalConst_sq_of_sub_sq_eq hab hw_cont hg_sq_int
    hdiff hcs
  rw [Iw_eq, Isum_eq, Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at hsq
  simpa only [w, projIcc_of_mem hab.le t.property] using hsq

/-- **1D Gagliardo–Nirenberg multiplicative interpolation inequality (pointwise form)**:
for `a < b`, `u : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2`, and `t : Icc a b`,
`|intervalRepresentativeL hab u t| ≤ gagliardoIntervalConst (b - a) * √‖value u‖ * √‖u‖`. -/
theorem abs_intervalRepresentativeL_le_gagliardo {a b : ℝ} (hab : a < b)
    (u : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2) (t : Icc a b) :
    |intervalRepresentativeL hab u t| ≤
      gagliardoIntervalConst (b - a) * Real.sqrt ‖value u‖ * Real.sqrt ‖u‖ := by
  have hsq := sq_intervalRepresentativeL_le_gagliardo_sq hab u t
  have hrhs_sq : (gagliardoIntervalConst (b - a) * Real.sqrt ‖value u‖ * Real.sqrt ‖u‖) ^ 2 =
      gagliardoIntervalConst (b - a) ^ 2 * ‖value u‖ * ‖u‖ := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (norm_nonneg _), Real.sq_sqrt (norm_nonneg _)]
  rw [← hrhs_sq] at hsq
  exact abs_le_of_sq_le_sq hsq
    (mul_nonneg (mul_nonneg (gagliardoIntervalConst_nonneg _) (Real.sqrt_nonneg _))
      (Real.sqrt_nonneg _))

/-- **1D Gagliardo–Nirenberg multiplicative interpolation inequality (`rpow` form)**:
`|intervalRepresentativeL hab u t| ≤
gagliardoIntervalConst (b - a) * ‖value u‖ ^ (1 / 2) * ‖u‖ ^ (1 / 2)`. -/
theorem abs_intervalRepresentativeL_le_gagliardo_rpow {a b : ℝ} (hab : a < b)
    (u : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2) (t : Icc a b) :
    |intervalRepresentativeL hab u t| ≤
      gagliardoIntervalConst (b - a) * ‖value u‖ ^ (1 / 2 : ℝ) * ‖u‖ ^ (1 / 2 : ℝ) := by
  simpa only [Real.sqrt_eq_rpow] using abs_intervalRepresentativeL_le_gagliardo hab u t

/-- **1D Gagliardo–Nirenberg multiplicative interpolation inequality (supremum-norm form)** on
`[a, b]` (`a < b`). -/
theorem norm_intervalRepresentativeL_le_gagliardo {a b : ℝ} (hab : a < b)
    (u : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2) :
    ‖intervalRepresentativeL hab u‖ ≤
      gagliardoIntervalConst (b - a) * Real.sqrt ‖value u‖ * Real.sqrt ‖u‖ :=
  (ContinuousMap.norm_le _ (mul_nonneg
    (mul_nonneg (gagliardoIntervalConst_nonneg _) (Real.sqrt_nonneg _))
    (Real.sqrt_nonneg _))).mpr fun t ↦
    (Real.norm_eq_abs _).trans_le (abs_intervalRepresentativeL_le_gagliardo hab u t)

/-- **1D Gagliardo–Nirenberg multiplicative interpolation inequality (supremum-norm `rpow` form)**
on `[a, b]` (`a < b`). -/
theorem norm_intervalRepresentativeL_le_gagliardo_rpow {a b : ℝ} (hab : a < b)
    (u : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2) :
    ‖intervalRepresentativeL hab u‖ ≤
      gagliardoIntervalConst (b - a) * ‖value u‖ ^ (1 / 2 : ℝ) * ‖u‖ ^ (1 / 2 : ℝ) := by
  simpa only [Real.sqrt_eq_rpow] using norm_intervalRepresentativeL_le_gagliardo hab u

/-- **Sharp zero-boundary 1D Gagliardo–Nirenberg inequality (pointwise form)**: for
`u ∈ w1p0Submodule volume ⟨Ioo a b, isOpen_Ioo⟩ 2` (`a < b`) and `t : Icc a b`,
`|intervalRepresentativeL hab u t| ≤ √2 * √‖value u‖ * √‖gradient u‖`, independent of `b - a`. -/
theorem abs_intervalRepresentativeL_le_sqrt_two_mul_of_mem_w1p0 {a b : ℝ} (hab : a < b)
    {u : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    (hu : u ∈ w1p0Submodule volume ⟨Ioo a b, isOpen_Ioo⟩ 2) (t : Icc a b) :
    |intervalRepresentativeL hab u t| ≤
      Real.sqrt 2 * Real.sqrt ‖value u‖ * Real.sqrt ‖gradient u‖ := by
  let s₀ : Icc a b := ⟨a, left_mem_Icc.mpr hab.le⟩
  have htrace : intervalTraceL hab u = 0 := intervalTraceL_eq_zero_of_mem_w1p0Submodule hab hu
  have hs₀ : intervalRepresentativeL hab u s₀ = 0 := by
    have hfst := congrArg Prod.fst htrace
    simpa only [intervalTraceL_apply, Prod.fst_zero] using hfst
  have hdiff := intervalRepresentativeL_sq_sub_sq hab u s₀ t
  rw [hs₀, zero_pow two_ne_zero, sub_zero] at hdiff
  have hcs := MeasureTheory.abs_intervalIntegral_mul_le_of_ae_eq s₀ t (value u) (gradient u)
    (value_ae_eq_intervalRepresentativeL hab u) EventuallyEq.rfl
  have hsq : intervalRepresentativeL hab u t ^ 2 ≤
      (Real.sqrt 2 * Real.sqrt ‖value u‖ * Real.sqrt ‖gradient u‖) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt zero_le_two, Real.sq_sqrt (norm_nonneg _),
      Real.sq_sqrt (norm_nonneg _)]
    linarith [le_abs_self (∫ τ in s₀.val..t.val,
      intervalRepresentativeL hab u (projIcc a b hab.le τ) * gradient u τ)]
  exact abs_le_of_sq_le_sq hsq
    (mul_nonneg (mul_nonneg (Real.sqrt_nonneg 2) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))

/-- **Sharp zero-boundary 1D Gagliardo–Nirenberg inequality (supremum-norm form)** on `[a, b]`
(`a < b`), with universal constant `√2` independent of `b - a`. -/
theorem norm_intervalRepresentativeL_le_sqrt_two_mul_of_mem_w1p0 {a b : ℝ} (hab : a < b)
    {u : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    (hu : u ∈ w1p0Submodule volume ⟨Ioo a b, isOpen_Ioo⟩ 2) :
    ‖intervalRepresentativeL hab u‖ ≤
      Real.sqrt 2 * Real.sqrt ‖value u‖ * Real.sqrt ‖gradient u‖ :=
  (ContinuousMap.norm_le _ (mul_nonneg
    (mul_nonneg (Real.sqrt_nonneg 2) (Real.sqrt_nonneg _))
    (Real.sqrt_nonneg _))).mpr fun t ↦
    (Real.norm_eq_abs _).trans_le
      (abs_intervalRepresentativeL_le_sqrt_two_mul_of_mem_w1p0 hab hu t)

end WeakGagliardo

/-! ### 3. Vector-Valued `L²` Norm and Gagliardo–Nirenberg Embeddings -/

section VectorGagliardo

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [OpensMeasurableSpace E] {mu : Measure E} [mu.IsAddHaarMeasure] {Omega : Opens E}
  {ι : Type*} [Fintype ι]

/-- Squared Euclidean `L²` norm `∑ i, ‖value (r i)‖ ^ 2` of a finite family
`r : ι → W1p mu Omega 2`. -/
def vecL2NormSq (r : ι → W1p mu Omega 2) : ℝ := ∑ i, ‖value (r i)‖ ^ 2

/-- Euclidean `L²` norm `√(∑ i, ‖value (r i)‖ ^ 2)` of a finite family `r : ι → W1p mu Omega 2`. -/
def vecL2Norm (r : ι → W1p mu Omega 2) : ℝ := Real.sqrt (vecL2NormSq r)

/-- Unfolding identity for `TauCeti.W1p.vecL2NormSq`. -/
theorem vecL2NormSq_def (r : ι → W1p mu Omega 2) :
    vecL2NormSq r = ∑ i, ‖value (r i)‖ ^ 2 := by
  exact Eq.refl _

/-- Unfolding identity for `TauCeti.W1p.vecL2Norm`. -/
theorem vecL2Norm_def (r : ι → W1p mu Omega 2) :
    vecL2Norm r = Real.sqrt (vecL2NormSq r) := by
  exact Eq.refl _

/-- Nonnegativity of `TauCeti.W1p.vecL2NormSq`. -/
theorem vecL2NormSq_nonneg (r : ι → W1p mu Omega 2) : 0 ≤ vecL2NormSq r :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Nonnegativity of `TauCeti.W1p.vecL2Norm`. -/
theorem vecL2Norm_nonneg (r : ι → W1p mu Omega 2) : 0 ≤ vecL2Norm r := Real.sqrt_nonneg _

/-- Squaring `TauCeti.W1p.vecL2Norm` recovers `TauCeti.W1p.vecL2NormSq`. -/
theorem vecL2Norm_sq (r : ι → W1p mu Omega 2) : vecL2Norm r ^ 2 = vecL2NormSq r :=
  Real.sq_sqrt (vecL2NormSq_nonneg r)

/-- Vanishing of `TauCeti.W1p.vecL2NormSq` on the zero family. -/
@[simp] theorem vecL2NormSq_zero : vecL2NormSq (0 : ι → W1p mu Omega 2) = 0 :=
  Finset.sum_eq_zero fun i _ ↦ by
    rw [Pi.zero_apply, ← valueL_apply, map_zero, norm_zero, zero_pow two_ne_zero]

/-- Vanishing of `TauCeti.W1p.vecL2Norm` on the zero family. -/
@[simp] theorem vecL2Norm_zero : vecL2Norm (0 : ι → W1p mu Omega 2) = 0 := by
  simp [vecL2Norm]

/-- Positive homogeneity of `TauCeti.W1p.vecL2NormSq`. -/
theorem vecL2NormSq_smul (c : ℝ) (r : ι → W1p mu Omega 2) :
    vecL2NormSq (c • r) = c ^ 2 * vecL2NormSq r := by
  rw [vecL2NormSq_def, vecL2NormSq_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [Pi.smul_apply, ← valueL_apply, map_smul, valueL_apply, norm_smul, Real.norm_eq_abs,
      mul_pow, sq_abs]

/-- Positive homogeneity of `TauCeti.W1p.vecL2Norm`. -/
theorem vecL2Norm_smul (c : ℝ) (r : ι → W1p mu Omega 2) :
    vecL2Norm (c • r) = |c| * vecL2Norm r := by
  rw [vecL2Norm_def, vecL2NormSq_smul, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs,
    ← vecL2Norm_def]

/-- Each component `L²` norm `‖value (r i)‖` is bounded by `TauCeti.W1p.vecL2Norm r`. -/
theorem norm_value_apply_le_vecL2Norm (r : ι → W1p mu Omega 2) (i : ι) :
    ‖value (r i)‖ ≤ vecL2Norm r :=
  (Real.le_sqrt (norm_nonneg _) (vecL2NormSq_nonneg r)).mpr
    (Finset.single_le_sum (f := fun j ↦ ‖value (r j)‖ ^ 2) (fun _ _ ↦ sq_nonneg _)
      (Finset.mem_univ i))

/-- Comparison `vecL2Norm r ≤ vecH1Norm r` for any finite family `r : ι → W1p mu Omega 2`. -/
theorem vecL2Norm_le_vecH1Norm (r : ι → W1p mu Omega 2) : vecL2Norm r ≤ vecH1Norm r := by
  rw [vecL2Norm_def, vecH1Norm_def, vecL2NormSq_def, vecH1NormSq_def]
  exact Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦
    pow_le_pow_left₀ (norm_nonneg _) (norm_value_le (r i)) 2)

end VectorGagliardo

/-- **Vector-valued Euclidean `ℓ²` Gagliardo–Nirenberg inequality on `(a, b)`** (`a < b`). -/
theorem sum_intervalRepresentativeL_sq_le_gagliardo_sq {a b : ℝ} (hab : a < b)
    {ι : Type*} [Fintype ι] (u : ι → W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2) (t : Icc a b) :
    ∑ i, intervalRepresentativeL hab (u i) t ^ 2 ≤
      gagliardoIntervalConst (b - a) ^ 2 * vecL2Norm u * vecH1Norm u := by
  have hcomp : ∑ i, intervalRepresentativeL hab (u i) t ^ 2 ≤
      gagliardoIntervalConst (b - a) ^ 2 * ∑ i, ‖value (u i)‖ * ‖u i‖ := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [← mul_assoc]
    exact sq_intervalRepresentativeL_le_gagliardo_sq hab (u i) t
  have hcs_sq : (∑ i, ‖value (u i)‖ * ‖u i‖) ^ 2 ≤ (vecL2Norm u * vecH1Norm u) ^ 2 := by
    rw [mul_pow, vecL2Norm_sq, vecH1Norm_sq, vecL2NormSq_def, vecH1NormSq_def]
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i ↦ ‖value (u i)‖) (fun i ↦ ‖u i‖)
  have hcs : ∑ i, ‖value (u i)‖ * ‖u i‖ ≤ vecL2Norm u * vecH1Norm u :=
    le_of_sq_le_sq hcs_sq (mul_nonneg (vecL2Norm_nonneg u) (vecH1Norm_nonneg u))
  calc ∑ i, intervalRepresentativeL hab (u i) t ^ 2
      ≤ gagliardoIntervalConst (b - a) ^ 2 * ∑ i, ‖value (u i)‖ * ‖u i‖ := hcomp
    _ ≤ gagliardoIntervalConst (b - a) ^ 2 * (vecL2Norm u * vecH1Norm u) :=
          mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
    _ = gagliardoIntervalConst (b - a) ^ 2 * vecL2Norm u * vecH1Norm u := by ring

/-- **Componentwise vector-valued Gagliardo–Nirenberg inequality on `(a, b)`** (`a < b`). -/
theorem abs_intervalRepresentativeL_apply_le_gagliardo {a b : ℝ} (hab : a < b)
    {ι : Type*} [Fintype ι] (u : ι → W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2) (i : ι) (t : Icc a b) :
    |intervalRepresentativeL hab (u i) t| ≤
      gagliardoIntervalConst (b - a) * Real.sqrt (vecL2Norm u) * Real.sqrt (vecH1Norm u) := by
  have hle : intervalRepresentativeL hab (u i) t ^ 2 ≤
      ∑ j, intervalRepresentativeL hab (u j) t ^ 2 :=
    Finset.single_le_sum (f := fun j ↦ intervalRepresentativeL hab (u j) t ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
  have hsq : intervalRepresentativeL hab (u i) t ^ 2 ≤
      (gagliardoIntervalConst (b - a) * Real.sqrt (vecL2Norm u) * Real.sqrt (vecH1Norm u)) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (vecL2Norm_nonneg u), Real.sq_sqrt (vecH1Norm_nonneg u)]
    exact hle.trans (sum_intervalRepresentativeL_sq_le_gagliardo_sq hab u t)
  exact abs_le_of_sq_le_sq hsq
    (mul_nonneg (mul_nonneg (gagliardoIntervalConst_nonneg _) (Real.sqrt_nonneg _))
      (Real.sqrt_nonneg _))

/-- **Supremum (`ℓ^∞`) vector-valued Gagliardo–Nirenberg inequality on `(a, b)`** (`a < b`). -/
theorem norm_intervalRepresentativeL_pi_le_gagliardo {a b : ℝ} (hab : a < b)
    {ι : Type*} [Fintype ι] (u : ι → W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2) (t : Icc a b) :
    ‖fun i ↦ intervalRepresentativeL hab (u i) t‖ ≤
      gagliardoIntervalConst (b - a) * Real.sqrt (vecL2Norm u) * Real.sqrt (vecH1Norm u) :=
  (pi_norm_le_iff_of_nonneg
    (mul_nonneg (mul_nonneg (gagliardoIntervalConst_nonneg _) (Real.sqrt_nonneg _))
      (Real.sqrt_nonneg _))).mpr fun i ↦ by
    rw [Real.norm_eq_abs]
    exact abs_intervalRepresentativeL_apply_le_gagliardo hab u i t

end TauCeti.W1p

namespace MeasureTheory

open TauCeti

/-! ### 4. Classical `HasDerivAt` and `C¹` Gagliardo–Nirenberg Wrappers -/

section ClassicalGagliardo

private lemma sq_le_gagliardo_sq_of_continuousOn_hasDerivAt {a b : ℝ} (hab : a < b)
    {f g : ℝ → ℝ} (hf_cont : ContinuousOn f (Icc a b))
    (hf : ∀ x ∈ Ioo a b, HasDerivAt f (g x) x) (hg : ContinuousOn g (Icc a b))
    {t : ℝ} (ht : t ∈ Icc a b) :
    f t ^ 2 ≤ gagliardoIntervalConst (b - a) ^ 2 *
      Real.sqrt (∫ s in a..b, f s ^ 2) * Real.sqrt (∫ s in a..b, (f s ^ 2 + g s ^ 2)) := by
  have hg_sq_int : IntegrableOn (fun τ ↦ g τ ^ 2) (Ioo a b) volume :=
    (hg.pow 2).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hfg_cont : ContinuousOn (fun τ ↦ 2 * (f τ * g τ)) (Icc a b) :=
    continuousOn_const.mul (hf_cont.mul hg)
  have hder_sq : ∀ τ ∈ Ioo a b, HasDerivAt (fun x ↦ f x ^ 2) (2 * (f τ * g τ)) τ := fun τ hτ ↦ by
    convert (hf τ hτ).mul (hf τ hτ) using 1
    · ext x; simp [sq]
    · ring
  have hdiff : ∀ s ∈ Icc a b, f t ^ 2 - f s ^ 2 = 2 * ∫ τ in s..t, f τ * g τ := by
    intro s hs; rw [← intervalIntegral.integral_const_mul]
    rcases le_total s t with hst | hts
    · have hsub : Icc s t ⊆ Icc a b := Icc_subset_Icc hs.1 ht.2
      exact (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hst ((hf_cont.pow 2).mono hsub)
        (fun τ hτ ↦ hder_sq τ ⟨lt_of_le_of_lt hs.1 hτ.1, lt_of_lt_of_le hτ.2 ht.2⟩)
        ((hfg_cont.mono hsub).intervalIntegrable_of_Icc hst)).symm
    · have hsub : Icc t s ⊆ Icc a b := Icc_subset_Icc ht.1 hs.2
      have hts_eq : ∫ τ in t..s, (2 * (f τ * g τ)) = f s ^ 2 - f t ^ 2 :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hts ((hf_cont.pow 2).mono hsub)
          (fun τ hτ ↦ hder_sq τ ⟨lt_of_le_of_lt ht.1 hτ.1, lt_of_lt_of_le hτ.2 hs.2⟩)
          ((hfg_cont.mono hsub).intervalIntegrable_of_Icc hts)
      rw [intervalIntegral.integral_symm, hts_eq]; ring
  let μ := volume.restrict (Ioo a b)
  have hf_mem : MemLp f 2 μ :=
    hf_cont.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo
      Ioo_subset_Icc_self 2
  have hg_mem : MemLp g 2 μ :=
    hg.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo
      Ioo_subset_Icc_self 2
  let fLp : Lp ℝ 2 μ := hf_mem.toLp f
  let gLp : Lp ℝ 2 μ := hg_mem.toLp g
  have hf_ae : fLp =ᵐ[μ] f := hf_mem.coeFn_toLp
  have hg_ae : gLp =ᵐ[μ] g := hg_mem.coeFn_toLp
  have hf_norm : ‖fLp‖ = Real.sqrt (∫ τ in Ioo a b, f τ ^ 2) := by
    have hint_f : ∫ τ in Ioo a b, f τ ^ 2 = ‖fLp‖ ^ 2 := by
      rw [← Lp.integral_norm_sq_eq_norm_sq fLp]
      refine integral_congr_ae ?_
      filter_upwards [hf_ae] with τ hτ
      rw [hτ, Real.norm_eq_abs, sq_abs]
    rw [hint_f, Real.sqrt_sq (norm_nonneg _)]
  have hg_norm : ‖gLp‖ = Real.sqrt (∫ τ in Ioo a b, g τ ^ 2) := by
    have hint_g : ∫ τ in Ioo a b, g τ ^ 2 = ‖gLp‖ ^ 2 := by
      rw [← Lp.integral_norm_sq_eq_norm_sq gLp]
      refine integral_congr_ae ?_
      filter_upwards [hg_ae] with τ hτ
      rw [hτ, Real.norm_eq_abs, sq_abs]
    rw [hint_g, Real.sqrt_sq (norm_nonneg _)]
  have hcs : ∀ s ∈ Icc a b, |∫ τ in s..t, f τ * g τ| ≤
      Real.sqrt (∫ τ in Ioo a b, f τ ^ 2) * Real.sqrt (∫ τ in Ioo a b, g τ ^ 2) := by
    intro s hs
    have h1 := abs_intervalIntegral_mul_le_of_ae_eq ⟨s, hs⟩ ⟨t, ht⟩ fLp gLp hf_ae hg_ae
    rwa [hf_norm, hg_norm] at h1
  have hsq := sq_le_gagliardoIntervalConst_sq_of_sub_sq_eq hab hf_cont hg_sq_int hdiff hcs
  have hI1 : ∫ τ in Ioo a b, f τ ^ 2 = ∫ s in a..b, f s ^ 2 := by
    rw [intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo]
  have hI2 : ∫ τ in Ioo a b, (f τ ^ 2 + g τ ^ 2) = ∫ s in a..b, (f s ^ 2 + g s ^ 2) := by
    rw [intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo]
  rwa [hI1, hI2] at hsq

/-- **Classical scalar 1D Gagliardo–Nirenberg inequality (`HasDerivAt` form)** on `[a, b]`
(`a < b`). -/
theorem abs_le_gagliardo_of_hasDerivAt {a b : ℝ} (hab : a < b) {f g : ℝ → ℝ}
    (hf : ∀ s ∈ Icc a b, HasDerivAt f (g s) s) (hg : ContinuousOn g (Icc a b))
    {t : ℝ} (ht : t ∈ Icc a b) :
    |f t| ≤ gagliardoIntervalConst (b - a) *
      Real.sqrt (Real.sqrt (∫ s in a..b, f s ^ 2)) *
      Real.sqrt (Real.sqrt (∫ s in a..b, (f s ^ 2 + g s ^ 2))) := by
  have hsq := sq_le_gagliardo_sq_of_continuousOn_hasDerivAt hab
    (fun s hs ↦ (hf s hs).continuousAt.continuousWithinAt)
    (fun s hs ↦ hf s (Ioo_subset_Icc_self hs)) hg ht
  have hint1_nn : 0 ≤ Real.sqrt (∫ s in a..b, f s ^ 2) := Real.sqrt_nonneg _
  have hint2_nn : 0 ≤ Real.sqrt (∫ s in a..b, (f s ^ 2 + g s ^ 2)) := Real.sqrt_nonneg _
  rw [← Real.sq_sqrt hint1_nn, ← Real.sq_sqrt hint2_nn, ← mul_pow, ← mul_pow] at hsq
  exact abs_le_of_sq_le_sq hsq
    (mul_nonneg (mul_nonneg (gagliardoIntervalConst_nonneg _) (Real.sqrt_nonneg _))
      (Real.sqrt_nonneg _))

/-- **Classical scalar 1D Gagliardo–Nirenberg inequality (`C¹` form)** on `[a, b]` (`a < b`). -/
theorem abs_le_gagliardo_of_contDiffOn {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Icc a b)) {t : ℝ} (ht : t ∈ Icc a b) :
    |f t| ≤ gagliardoIntervalConst (b - a) *
      Real.sqrt (Real.sqrt (∫ s in a..b, f s ^ 2)) *
      Real.sqrt (Real.sqrt (∫ s in a..b, (f s ^ 2 + deriv f s ^ 2))) := by
  let g : ℝ → ℝ := derivWithin f (Icc a b)
  have hg_cont : ContinuousOn g (Icc a b) :=
    hf.continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl
  have hf_der : ∀ x ∈ Ioo a b, HasDerivAt f (g x) x := fun x hx ↦ by
    have hnhds : Icc a b ∈ 𝓝 x := Icc_mem_nhds hx.1 hx.2
    rw [show g x = deriv f x from derivWithin_of_mem_nhds hnhds]
    exact (((hf x (Ioo_subset_Icc_self hx)).contDiffAt hnhds).differentiableAt
      one_ne_zero).hasDerivAt
  have hsq := sq_le_gagliardo_sq_of_continuousOn_hasDerivAt hab hf.continuousOn hf_der hg_cont ht
  have hint_eq : ∫ s in a..b, (f s ^ 2 + g s ^ 2) = ∫ s in a..b, (f s ^ 2 + deriv f s ^ 2) := by
    rw [intervalIntegral.integral_of_le hab.le, intervalIntegral.integral_of_le hab.le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by
      rw [show g s = deriv f s from derivWithin_of_mem_nhds (Icc_mem_nhds hs.1 hs.2)]
  rw [hint_eq, ← Real.sq_sqrt (Real.sqrt_nonneg (∫ s in a..b, f s ^ 2)),
    ← Real.sq_sqrt (Real.sqrt_nonneg (∫ s in a..b, (f s ^ 2 + deriv f s ^ 2))),
    ← mul_pow, ← mul_pow] at hsq
  exact abs_le_of_sq_le_sq hsq
    (mul_nonneg (mul_nonneg (gagliardoIntervalConst_nonneg _) (Real.sqrt_nonneg _))
      (Real.sqrt_nonneg _))

private lemma hasDerivAt_pi_apply {ι : Type*} [Finite ι] {r dr : ℝ → ι → ℝ} {s : ℝ}
    (hr : HasDerivAt r (dr s) s) (i : ι) :
    HasDerivAt (fun u ↦ r u i) (dr s i) s :=
  have := Fintype.ofFinite ι
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).hasFDerivAt.comp_hasDerivAt s hr

/-- **Classical vector-valued Euclidean `ℓ²` Gagliardo–Nirenberg inequality (`HasDerivAt` form)** on
`[a, b]` (`a < b`). -/
theorem sum_sq_le_gagliardo_sq_of_hasDerivAt {a b : ℝ} (hab : a < b)
    {ι : Type*} [Fintype ι] {r dr : ℝ → ι → ℝ}
    (hr : ∀ s ∈ Icc a b, HasDerivAt r (dr s) s) (hdr : ContinuousOn dr (Icc a b))
    {t : ℝ} (ht : t ∈ Icc a b) :
    ∑ i, r t i ^ 2 ≤ gagliardoIntervalConst (b - a) ^ 2 *
      Real.sqrt (∑ i, ∫ s in a..b, r s i ^ 2) *
      Real.sqrt (∑ i, ∫ s in a..b, (r s i ^ 2 + dr s i ^ 2)) := by
  have hcomp : ∑ i, r t i ^ 2 ≤ gagliardoIntervalConst (b - a) ^ 2 *
      ∑ i, Real.sqrt (∫ s in a..b, r s i ^ 2) *
        Real.sqrt (∫ s in a..b, (r s i ^ 2 + dr s i ^ 2)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [← mul_assoc]
    exact sq_le_gagliardo_sq_of_continuousOn_hasDerivAt hab
      (fun s hs ↦ (hasDerivAt_pi_apply (hr s hs) i).continuousAt.continuousWithinAt)
      (fun s hs ↦ hasDerivAt_pi_apply (hr s (Ioo_subset_Icc_self hs)) i)
      ((continuous_apply i).comp_continuousOn hdr) ht
  set A := ∑ i, ∫ s in a..b, r s i ^ 2
  set B := ∑ i, ∫ s in a..b, (r s i ^ 2 + dr s i ^ 2)
  have hA_nn : 0 ≤ A := Finset.sum_nonneg fun _ _ ↦
    intervalIntegral.integral_nonneg hab.le fun _ _ ↦ sq_nonneg _
  have hB_nn : 0 ≤ B := Finset.sum_nonneg fun _ _ ↦
    intervalIntegral.integral_nonneg hab.le fun _ _ ↦ by positivity
  have hcs_sq : (∑ i, Real.sqrt (∫ s in a..b, r s i ^ 2) *
      Real.sqrt (∫ s in a..b, (r s i ^ 2 + dr s i ^ 2))) ^ 2 ≤
      (Real.sqrt A * Real.sqrt B) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hA_nn, Real.sq_sqrt hB_nn]
    calc (∑ i, Real.sqrt (∫ s in a..b, r s i ^ 2) *
            Real.sqrt (∫ s in a..b, (r s i ^ 2 + dr s i ^ 2))) ^ 2
        ≤ (∑ i, Real.sqrt (∫ s in a..b, r s i ^ 2) ^ 2) *
            (∑ i, Real.sqrt (∫ s in a..b, (r s i ^ 2 + dr s i ^ 2)) ^ 2) :=
              Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
      _ = A * B := by
            congr 1
            · exact Finset.sum_congr rfl fun i _ ↦
                Real.sq_sqrt (intervalIntegral.integral_nonneg hab.le fun _ _ ↦ sq_nonneg _)
            · exact Finset.sum_congr rfl fun i _ ↦
                Real.sq_sqrt (intervalIntegral.integral_nonneg hab.le fun _ _ ↦ by positivity)
  have hcs := le_of_sq_le_sq hcs_sq (mul_nonneg (Real.sqrt_nonneg A) (Real.sqrt_nonneg B))
  calc ∑ i, r t i ^ 2
      ≤ gagliardoIntervalConst (b - a) ^ 2 *
          ∑ i, Real.sqrt (∫ s in a..b, r s i ^ 2) *
            Real.sqrt (∫ s in a..b, (r s i ^ 2 + dr s i ^ 2)) := hcomp
    _ ≤ gagliardoIntervalConst (b - a) ^ 2 * (Real.sqrt A * Real.sqrt B) :=
          mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
    _ = gagliardoIntervalConst (b - a) ^ 2 * Real.sqrt A * Real.sqrt B := by ring

/-- **Classical vector-valued supremum (`ℓ^∞`) Gagliardo–Nirenberg inequality (`HasDerivAt` form)**
on `[a, b]` (`a < b`). -/
theorem norm_le_gagliardo_of_hasDerivAt {a b : ℝ} (hab : a < b)
    {ι : Type*} [Fintype ι] {r dr : ℝ → ι → ℝ}
    (hr : ∀ s ∈ Icc a b, HasDerivAt r (dr s) s) (hdr : ContinuousOn dr (Icc a b))
    {t : ℝ} (ht : t ∈ Icc a b) :
    ‖r t‖ ≤ gagliardoIntervalConst (b - a) *
      Real.sqrt (Real.sqrt (∑ i, ∫ s in a..b, r s i ^ 2)) *
      Real.sqrt (Real.sqrt (∑ i, ∫ s in a..b, (r s i ^ 2 + dr s i ^ 2))) := by
  refine (pi_norm_le_iff_of_nonneg
    (mul_nonneg (mul_nonneg (gagliardoIntervalConst_nonneg _) (Real.sqrt_nonneg _))
      (Real.sqrt_nonneg _))).mpr fun i ↦ ?_
  rw [Real.norm_eq_abs]
  have hle : r t i ^ 2 ≤ ∑ j, r t j ^ 2 :=
    Finset.single_le_sum (f := fun j ↦ r t j ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
  have hsq : r t i ^ 2 ≤ (gagliardoIntervalConst (b - a) *
      Real.sqrt (Real.sqrt (∑ j, ∫ s in a..b, r s j ^ 2)) *
      Real.sqrt (Real.sqrt (∑ j, ∫ s in a..b, (r s j ^ 2 + dr s j ^ 2)))) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt (Real.sqrt_nonneg _)]
    exact hle.trans (sum_sq_le_gagliardo_sq_of_hasDerivAt hab hr hdr ht)
  exact abs_le_of_sq_le_sq hsq
    (mul_nonneg (mul_nonneg (gagliardoIntervalConst_nonneg _) (Real.sqrt_nonneg _))
      (Real.sqrt_nonneg _))

/-- **Classical vector-valued supremum (`ℓ^∞`) Gagliardo–Nirenberg inequality (`C¹` form)** on
`[a, b]` (`a < b`). -/
theorem norm_le_gagliardo_of_contDiffOn {a b : ℝ} (hab : a < b)
    {ι : Type*} [Fintype ι] {r : ℝ → ι → ℝ} (hr : ContDiffOn ℝ 1 r (Icc a b))
    {t : ℝ} (ht : t ∈ Icc a b) :
    ‖r t‖ ≤ gagliardoIntervalConst (b - a) *
      Real.sqrt (Real.sqrt (∑ i, ∫ s in a..b, r s i ^ 2)) *
      Real.sqrt (Real.sqrt (∑ i, ∫ s in a..b, (r s i ^ 2 + deriv (fun u ↦ r u i) s ^ 2))) := by
  refine (pi_norm_le_iff_of_nonneg
    (mul_nonneg (mul_nonneg (gagliardoIntervalConst_nonneg _) (Real.sqrt_nonneg _))
      (Real.sqrt_nonneg _))).mpr fun i ↦ ?_
  rw [Real.norm_eq_abs]
  have hri : ContDiffOn ℝ 1 (fun u ↦ r u i) (Icc a b) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).contDiff.comp_contDiffOn hr
  have h1 : Real.sqrt (Real.sqrt (∫ s in a..b, r s i ^ 2)) ≤
      Real.sqrt (Real.sqrt (∑ j, ∫ s in a..b, r s j ^ 2)) :=
    Real.sqrt_le_sqrt (Real.sqrt_le_sqrt (Finset.single_le_sum
      (f := fun j ↦ ∫ s in a..b, r s j ^ 2)
      (fun _ _ ↦ intervalIntegral.integral_nonneg hab.le fun _ _ ↦ sq_nonneg _)
      (Finset.mem_univ i)))
  have h2 : Real.sqrt (Real.sqrt (∫ s in a..b, (r s i ^ 2 + deriv (fun u ↦ r u i) s ^ 2))) ≤
      Real.sqrt (Real.sqrt (∑ j, ∫ s in a..b, (r s j ^ 2 + deriv (fun u ↦ r u j) s ^ 2))) :=
    Real.sqrt_le_sqrt (Real.sqrt_le_sqrt (Finset.single_le_sum
      (f := fun j ↦ ∫ s in a..b, (r s j ^ 2 + deriv (fun u ↦ r u j) s ^ 2))
      (fun _ _ ↦ intervalIntegral.integral_nonneg hab.le fun _ _ ↦ by positivity)
      (Finset.mem_univ i)))
  have hbase := abs_le_gagliardo_of_contDiffOn hab hri ht
  have hmul1 : gagliardoIntervalConst (b - a) * Real.sqrt (Real.sqrt (∫ s in a..b, r s i ^ 2)) ≤
      gagliardoIntervalConst (b - a) * Real.sqrt (Real.sqrt (∑ j, ∫ s in a..b, r s j ^ 2)) :=
    mul_le_mul_of_nonneg_left h1 (gagliardoIntervalConst_nonneg _)
  have hmul2 : gagliardoIntervalConst (b - a) *
      Real.sqrt (Real.sqrt (∫ s in a..b, r s i ^ 2)) *
      Real.sqrt (Real.sqrt (∫ s in a..b, (r s i ^ 2 + deriv (fun u ↦ r u i) s ^ 2))) ≤
      gagliardoIntervalConst (b - a) * Real.sqrt (Real.sqrt (∑ j, ∫ s in a..b, r s j ^ 2)) *
      Real.sqrt (Real.sqrt (∑ j, ∫ s in a..b, (r s j ^ 2 + deriv (fun u ↦ r u j) s ^ 2))) :=
    mul_le_mul hmul1 h2 (Real.sqrt_nonneg _)
      (mul_nonneg (gagliardoIntervalConst_nonneg _) (Real.sqrt_nonneg _))
  exact hbase.trans hmul2

end ClassicalGagliardo

/-! ### 5. Concrete Zero-Boundary Witness and Boundary-Condition Necessity on `(-1, 1)` -/

section Witnesses

private def unitSymmetricQuadFn (t : ℝ) : ℝ := 1 - t ^ 2

private lemma contDiff_unitSymmetricQuadFn : ContDiff ℝ 1 unitSymmetricQuadFn :=
  contDiff_const.sub (contDiff_id.pow 2)

private lemma deriv_unitSymmetricQuadFn (t : ℝ) : deriv unitSymmetricQuadFn t = -2 * t := by
  have hsq : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * t) t := by
    convert (hasDerivAt_id' t).mul (hasDerivAt_id' t) using 1
    · ext x; simp [sq]
    · ring
  have hd : HasDerivAt unitSymmetricQuadFn (-2 * t) t := by
    convert (hasDerivAt_const t (1 : ℝ)).sub hsq using 1
    · ext x; rfl
    · ring
  exact hd.deriv

/-- Existence of a `W^{1,2}(-1, 1)` Sobolev representative for `t ↦ 1 - t²` with weak derivative
`-2 t`. -/
theorem exists_unitSymmetricQuadW1p :
    ∃ u : W1p volume ⟨Ioo (-1 : ℝ) 1, isOpen_Ioo⟩ 2,
      W1p.value u =ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)] (fun t ↦ 1 - t ^ 2) ∧
      W1p.gradient u =ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)] fun t ↦ -2 * t := by
  have hcont_mul : Continuous (fun t : ℝ ↦ -2 * t) := continuous_const.mul continuous_id
  have hcont : ContinuousOn (deriv unitSymmetricQuadFn) (Icc (-1 : ℝ) 1) :=
    hcont_mul.continuousOn.congr fun t _ ↦ deriv_unitSymmetricQuadFn t
  have hdf_mem : MemLp (deriv unitSymmetricQuadFn) 2 (volume.restrict (Ioo (-1 : ℝ) 1)) :=
    hcont.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo
      Ioo_subset_Icc_self 2
  have hac : AbsolutelyContinuousOnInterval unitSymmetricQuadFn (-1) 1 :=
    (contDiff_unitSymmetricQuadFn.contDiffOn (s := uIcc (-1) 1)).absolutelyContinuousOnInterval
  obtain ⟨u, huv, hug⟩ := hac.exists_w1p_value_gradient_ae_eq hdf_mem
  exact ⟨u, huv, hug.trans (Eventually.of_forall fun t ↦ deriv_unitSymmetricQuadFn t)⟩

/-- Concrete zero-boundary Sobolev class `t ↦ 1 - t²` in `W^{1,2}_0(-1, 1)`. -/
def unitSymmetricQuadW1p0 : W1p volume ⟨Ioo (-1 : ℝ) 1, isOpen_Ioo⟩ 2 :=
  exists_unitSymmetricQuadW1p.choose

/-- The continuous representative of `MeasureTheory.unitSymmetricQuadW1p0` on `[-1, 1]` is
`1 - t²`. -/
theorem intervalRepresentativeL_unitSymmetricQuadW1p0 (t : Icc (-1 : ℝ) 1) :
    W1p.intervalRepresentativeL (by norm_num : (-1 : ℝ) < 1) unitSymmetricQuadW1p0 t =
      1 - t.val ^ 2 := by
  have hab : (-1 : ℝ) < 1 := by norm_num
  have heq : W1p.intervalRepresentativeL hab unitSymmetricQuadW1p0 =
      ⟨fun s : Icc (-1 : ℝ) 1 ↦ 1 - s.val ^ 2,
        contDiff_unitSymmetricQuadFn.continuous.comp continuous_subtype_val⟩ := by
    refine (W1p.intervalRepresentativeL_eq_iff hab _ _).2 ?_
    filter_upwards [exists_unitSymmetricQuadW1p.choose_spec.1, ae_restrict_mem measurableSet_Ioo]
      with x hx hmem
    have hx' : W1p.value unitSymmetricQuadW1p0 x = 1 - x ^ 2 := hx
    simp only [projIcc_of_mem hab.le (Ioo_subset_Icc_self hmem)]
    change W1p.value unitSymmetricQuadW1p0 x = 1 - x ^ 2
    exact hx'
  exact congrArg (fun f : C(Icc (-1 : ℝ) 1, ℝ) ↦ f t) heq

/-- Membership of `MeasureTheory.unitSymmetricQuadW1p0` in
`TauCeti.w1p0Submodule volume ⟨Ioo (-1) 1, _⟩ 2`. -/
theorem unitSymmetricQuadW1p0_mem :
    unitSymmetricQuadW1p0 ∈ w1p0Submodule volume ⟨Ioo (-1 : ℝ) 1, isOpen_Ioo⟩ 2 := by
  have hab : (-1 : ℝ) < 1 := by norm_num
  rw [W1p.mem_w1p0Submodule_iff_intervalTraceL_eq_zero (p := 2) ENNReal.ofNat_ne_top hab,
    W1p.intervalTraceL_apply]
  apply Prod.ext
  · simpa using intervalRepresentativeL_unitSymmetricQuadW1p0 ⟨-1, by norm_num⟩
  · simpa using intervalRepresentativeL_unitSymmetricQuadW1p0 ⟨1, by norm_num⟩

/-- Exact midpoint evaluation `|u(0)| = 1` on `(-1, 1)` witnessing both the zero-boundary and
general 1D Gagliardo–Nirenberg inequalities. -/
theorem abs_unitSymmetricQuadW1p0_zero :
    |W1p.intervalRepresentativeL (by norm_num : (-1 : ℝ) < 1) unitSymmetricQuadW1p0
      ⟨0, by norm_num⟩| = 1 := by
  rw [intervalRepresentativeL_unitSymmetricQuadW1p0]
  norm_num

/-- **Necessity of the zero-boundary hypothesis for the length-free `√2` constant**: on `(-1, 1)`,
the constant function `u = W1p.const 1` violates `|u(0)| ≤ √2 * √‖value u‖ * √‖gradient u‖`. -/
theorem not_sqrt_two_bound_outside_w1p0 :
    ¬ ∀ u : W1p volume ⟨Ioo (-1 : ℝ) 1, isOpen_Ioo⟩ 2,
      |W1p.intervalRepresentativeL (by norm_num : (-1 : ℝ) < 1) u ⟨0, by norm_num⟩| ≤
        Real.sqrt 2 * Real.sqrt ‖W1p.value u‖ * Real.sqrt ‖W1p.gradient u‖ := by
  intro h
  have h1 := h (W1p.const 1)
  rw [W1p.intervalRepresentativeL_const, ContinuousMap.const_apply, abs_one, W1p.gradient_const,
    norm_zero, Real.sqrt_zero, mul_zero] at h1
  linarith

end Witnesses

end MeasureTheory
