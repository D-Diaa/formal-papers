module

public import TauCeti.Analysis.BoundedVariation.Space
public import TauCeti.Analysis.Sobolev.W1p.Basic

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Analysis.Sobolev.WeakDeriv.Lipschitz

/-!
# One-Dimensional `C¹` Equivalence between `W^{1,1}`, `L¹` Derivative, and `BV`

This module characterizes membership of a continuously differentiable function
`u ∈ C¹(a, b)` on a nonempty bounded open interval `(a, b) ⊂ ℝ` in the first-order Sobolev space
`W^{1,1}(a, b)` and in the bounded variation space `BV(a, b)`, and establishes the classical
oscillating counterexample `x ↦ x sin(1 / x)` on `[0, 1]`.

On any nonempty bounded open interval `(a, b)`:
1. For `u ∈ C¹(a, b)`, the distributional total variation `TauCeti.totalVariationOn` equals
   `∫⁻ x in Ioo a b, ‖deriv u x‖ₑ`.
2. Integrability of `deriv u` on `(a, b)` automatically implies boundedness and `L¹`-integrability
   of `u` on `(a, b)` via the fundamental theorem of calculus.
3. Consequently, for `u ∈ C¹(a, b)`, admitting a `W^{1,1}(a, b)` representative, having
   `deriv u ∈ L¹(a, b)`, and satisfying `TauCeti.MemBV` on `(a, b)` are mutually equivalent.
4. Sharpness: the continuous function `TauCeti.oscillatingSinInv`, equal to `x sin(1 / x)` for
   `x ≠ 0` and `0` at `0`, is `C¹` on `(0, 1)` and continuous on `[0, 1]`, yet fails to belong
   to `W^{1,1}(0, 1)` and `BV(0, 1)`.

## Main declarations

* `TauCeti.abs_sub_le_setIntegral_norm_deriv`: pointwise oscillation bound for `C¹(a, b)`
  functions with integrable derivative.
* `TauCeti.integrableOn_of_contDiffOn_of_integrableOn_deriv`: automatic `L¹` integrability of a
  `C¹(a, b)` function with `L¹` derivative.
* `TauCeti.totalVariationOn_Ioo_eq_setLIntegral_enorm_deriv`: exact distributional variation
  formula `|Du|(a, b) = ∫_{(a, b)} |u'|`.
* `TauCeti.memBV_Ioo_iff_integrableOn_deriv`,
  `TauCeti.exists_w1p_value_ae_eq_Ioo_iff_integrableOn_deriv`,
  `TauCeti.exists_w1p_value_ae_eq_Ioo_iff_memBV`,
  `TauCeti.tfae_w11_deriv_integrable_memBV_Ioo`: three-way equivalence between `W^{1,1}(a, b)`,
  `u' ∈ L¹(a, b)`, and `BV(a, b)` for `u ∈ C¹(a, b)`.
* `TauCeti.oscillatingSinInv`, `TauCeti.continuous_oscillatingSinInv`,
  `TauCeti.contDiffOn_oscillatingSinInv`, `TauCeti.not_integrableOn_deriv_oscillatingSinInv`,
  `TauCeti.not_memBV_oscillatingSinInv`, `TauCeti.not_exists_w1p_oscillatingSinInv`: sharp
  continuous `C¹(0, 1)` counterexample outside `W^{1,1}(0, 1)` and `BV(0, 1)`.
* `TauCeti.memBV_id_Ioo`, `TauCeti.exists_w1p_value_ae_eq_id_Ioo`: positive witness on `(0, 1)`.
-/

public section

noncomputable section

namespace TauCeti

open Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal Interval Topology

/-! ### One-dimensional `C¹` equivalence between `W^{1,1}`, `L¹` derivative, and `BV` -/

section OneDimEquiv

private lemma fderiv_eq_smulRight_deriv (u : ℝ → ℝ) (x : ℝ) :
    fderiv ℝ u x = ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv u x) :=
  ContinuousLinearMap.ext_ring (by
    simp only [ContinuousLinearMap.smulRight_apply, one_apply_eq_self, one_smul]
    rfl)

private lemma integrableOn_fderiv_iff_integrableOn_deriv {u : ℝ → ℝ} {s : Set ℝ} :
    IntegrableOn (fderiv ℝ u) s volume ↔ IntegrableOn (deriv u) s volume := by
  have hfn : fderiv ℝ u =
      fun x ↦ ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv u x) := by
    ext x
    simp [fderiv_eq_smulRight_deriv]
  have heval : deriv u = fun x ↦ fderiv ℝ u x 1 := rfl
  constructor
  · intro h
    rw [heval]
    exact (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).integrable_comp h
  · intro h
    rw [hfn]
    exact (ContinuousLinearMap.smulRightL ℝ ℝ ℝ (1 : ℝ →L[ℝ] ℝ)).integrable_comp h

private lemma norm_fderiv_eq_norm_deriv (u : ℝ → ℝ) (x : ℝ) :
    ‖fderiv ℝ u x‖ = ‖deriv u x‖ := by
  rw [fderiv_eq_smulRight_deriv, ContinuousLinearMap.norm_smulRight_apply]
  simp

/-- Pointwise oscillation bound on a bounded open interval `(a, b)`: for `u ∈ C¹(a, b)` with
`u' ∈ L¹(a, b)` and `x, y ∈ (a, b)`, `|u x - u y| ≤ ∫ t in Ioo a b, ‖deriv u t‖`. -/
theorem abs_sub_le_setIntegral_norm_deriv {a b : ℝ} {u : ℝ → ℝ}
    (hu : ContDiffOn ℝ 1 u (Ioo a b)) (hdu : IntegrableOn (deriv u) (Ioo a b) volume)
    {x y : ℝ} (hx : x ∈ Ioo a b) (hy : y ∈ Ioo a b) :
    |u y - u x| ≤ ∫ t in Ioo a b, ‖deriv u t‖ := by
  have huIcc_sub : uIcc x y ⊆ Ioo a b := fun t ht ↦
    ⟨lt_of_lt_of_le (lt_min hx.1 hy.1) ht.1, lt_of_le_of_lt ht.2 (max_lt hx.2 hy.2)⟩
  have huIoc_sub : Ι x y ⊆ Ioo a b := uIoc_subset_uIcc.trans huIcc_sub
  have hftc : ∫ t in x..y, deriv u t = u y - u x := by
    refine intervalIntegral.integral_deriv_eq_sub (fun t ht ↦ ?_) ?_
    · have ht' : t ∈ Ioo a b := huIcc_sub ht
      exact ((hu t ht').contDiffAt (Ioo_mem_nhds ht'.1 ht'.2)).differentiableAt one_ne_zero
    · exact ((hu.continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl).mono huIcc_sub).intervalIntegrable
  calc
    |u y - u x| = ‖∫ t in x..y, deriv u t‖ := by rw [hftc, Real.norm_eq_abs]
    _ ≤ ∫ t in Ι x y, ‖deriv u t‖ := intervalIntegral.norm_integral_le_integral_norm_uIoc
    _ ≤ ∫ t in Ioo a b, ‖deriv u t‖ :=
      setIntegral_mono_set hdu.norm (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (Eventually.of_forall fun _ ht ↦ huIoc_sub ht)

/-- Any `C¹` function on a bounded open interval `(a, b)` whose derivative is integrable on
`(a, b)` is itself integrable on `(a, b)`. -/
theorem integrableOn_of_contDiffOn_of_integrableOn_deriv {a b : ℝ} {u : ℝ → ℝ}
    (hu : ContDiffOn ℝ 1 u (Ioo a b)) (hdu : IntegrableOn (deriv u) (Ioo a b) volume) :
    IntegrableOn u (Ioo a b) volume := by
  rcases le_or_gt b a with hba | hab
  · simp [Ioo_eq_empty_of_le hba]
  · let c : ℝ := (a + b) / 2
    have hc : c ∈ Ioo a b := ⟨by dsimp [c]; linarith, by dsimp [c]; linarith⟩
    let M : ℝ := |u c| + ∫ t in Ioo a b, ‖deriv u t‖
    have hbound : ∀ x ∈ Ioo a b, ‖u x‖ ≤ M := by
      intro x hx
      have hosc := abs_sub_le_setIntegral_norm_deriv hu hdu hc hx
      have htri : |u x| ≤ |u x - u c| + |u c| := by
        simpa [sub_add_cancel] using abs_add_le (u x - u c) (u c)
      dsimp [M]
      simp_rw [Real.norm_eq_abs] at hosc ⊢
      linarith
    have hmeas : AEStronglyMeasurable u (volume.restrict (Ioo a b)) :=
      hu.continuousOn.aestronglyMeasurable measurableSet_Ioo
    have hconst : IntegrableOn (fun _ : ℝ ↦ M) (Ioo a b) volume :=
      integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
    exact hconst.mono' hmeas ((ae_restrict_iff' measurableSet_Ioo).mpr
      (Eventually.of_forall fun x hx ↦ hbound x hx))

/-- For `u ∈ C¹(a, b)`, the distributional total variation on `(a, b)` equals the extended
integral `∫⁻ x in Ioo a b, ‖deriv u x‖ₑ`. -/
theorem totalVariationOn_Ioo_eq_setLIntegral_enorm_deriv {a b : ℝ} {u : ℝ → ℝ}
    (hu : ContDiffOn ℝ 1 u (Ioo a b)) :
    totalVariationOn volume ⟨Ioo a b, isOpen_Ioo⟩ u = ∫⁻ x in Ioo a b, ‖deriv u x‖ₑ := by
  have hloc : LocallyLipschitzOn (Ioo a b) u := hu.locallyLipschitzOn (convex_Ioo a b)
  rw [hloc.totalVariationOn_eq_setLIntegral_enorm_fderiv]
  refine setLIntegral_congr_fun measurableSet_Ioo fun x _ ↦ ?_
  rw [← ofReal_norm, ← ofReal_norm, norm_fderiv_eq_norm_deriv]

/-- For `u ∈ C¹(a, b)`, membership in `BV(a, b)` is equivalent to `u' ∈ L¹(a, b)`. -/
theorem memBV_Ioo_iff_integrableOn_deriv {a b : ℝ} {u : ℝ → ℝ}
    (hu : ContDiffOn ℝ 1 u (Ioo a b)) :
    MemBV volume ⟨Ioo a b, isOpen_Ioo⟩ u ↔ IntegrableOn (deriv u) (Ioo a b) volume := by
  have hloc : LocallyLipschitzOn (Ioo a b) u := hu.locallyLipschitzOn (convex_Ioo a b)
  have hweak : HasWeakFDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ u (fderiv ℝ u) :=
    hloc.hasWeakFDerivOn_fderiv
  rw [memBV_iff, hweak.totalVariationOn_lt_top_iff_integrableOn,
    integrableOn_fderiv_iff_integrableOn_deriv]
  exact ⟨fun h ↦ h.2, fun hdu ↦ ⟨integrableOn_of_contDiffOn_of_integrableOn_deriv hu hdu, hdu⟩⟩

/-- For `u ∈ C¹(a, b)`, admitting a `W^{1,1}(a, b)` representative is equivalent to
`u' ∈ L¹(a, b)`. -/
theorem exists_w1p_value_ae_eq_Ioo_iff_integrableOn_deriv {a b : ℝ} {u : ℝ → ℝ}
    (hu : ContDiffOn ℝ 1 u (Ioo a b)) :
    (∃ w : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 1,
        W1p.value w =ᵐ[volume.restrict (Ioo a b)] u) ↔
      IntegrableOn (deriv u) (Ioo a b) volume := by
  set Ω : Opens ℝ := ⟨Ioo a b, isOpen_Ioo⟩
  have hloc : LocallyLipschitzOn (Ioo a b) u := hu.locallyLipschitzOn (convex_Ioo a b)
  have hweak : HasWeakFDerivOn volume Ω u (fderiv ℝ u) := hloc.hasWeakFDerivOn_fderiv
  constructor
  · rintro ⟨w, hw⟩
    have hw_deriv : HasWeakFDerivOn volume Ω u (fun x ↦ innerSL ℝ (W1p.gradient w x)) :=
      (W1p.hasWeakFDerivOn w).congr_ae hw
    have hae : fderiv ℝ u =ᵐ[volume.restrict (Ioo a b)]
        fun x ↦ innerSL ℝ (W1p.gradient w x) := hweak.ae_eq hw_deriv
    have hgrad_int : IntegrableOn (fun x ↦ innerSL ℝ (W1p.gradient w x)) (Ioo a b) volume := by
      have h1 : IntegrableOn (W1p.gradient w : ℝ → ℝ) (Ioo a b) volume :=
        memLp_one_iff_integrable.mp (Lp.memLp (W1p.gradient w))
      exact (innerSL ℝ (E := ℝ)).integrable_comp h1
    exact integrableOn_fderiv_iff_integrableOn_deriv.mp (hgrad_int.congr hae.symm)
  · intro hdu
    have hu_int : IntegrableOn u (Ioo a b) volume :=
      integrableOn_of_contDiffOn_of_integrableOn_deriv hu hdu
    have hfd_int : IntegrableOn (fderiv ℝ u) (Ioo a b) volume :=
      integrableOn_fderiv_iff_integrableOn_deriv.mpr hdu
    obtain ⟨w, hw_val, -⟩ := W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn
      (mu := volume) (Omega := Ω) (p := 1)
      (memLp_one_iff_integrable.mpr hu_int) (memLp_one_iff_integrable.mpr hfd_int) hweak
    exact ⟨w, hw_val⟩

/-- For `u ∈ C¹(a, b)`, admitting a `W^{1,1}(a, b)` representative is equivalent to belonging to
`BV(a, b)`. -/
theorem exists_w1p_value_ae_eq_Ioo_iff_memBV {a b : ℝ} {u : ℝ → ℝ}
    (hu : ContDiffOn ℝ 1 u (Ioo a b)) :
    (∃ w : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 1,
        W1p.value w =ᵐ[volume.restrict (Ioo a b)] u) ↔
      MemBV volume ⟨Ioo a b, isOpen_Ioo⟩ u :=
  (exists_w1p_value_ae_eq_Ioo_iff_integrableOn_deriv hu).trans
    (memBV_Ioo_iff_integrableOn_deriv hu).symm

/-- **Three-way equivalence on `(a, b)` for `C¹` functions.** For `u ∈ C¹(a, b)`, the conditions
(1) `u` represents an element of `W^{1,1}(a, b)`, (2) `deriv u ∈ L¹(a, b)`, and
(3) `u ∈ BV(a, b)` are equivalent. -/
theorem tfae_w11_deriv_integrable_memBV_Ioo {a b : ℝ} {u : ℝ → ℝ}
    (hu : ContDiffOn ℝ 1 u (Ioo a b)) :
    [ ∃ w : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 1,
        W1p.value w =ᵐ[volume.restrict (Ioo a b)] u,
      IntegrableOn (deriv u) (Ioo a b) volume,
      MemBV volume ⟨Ioo a b, isOpen_Ioo⟩ u ].TFAE := by
  tfae_have 1 ↔ 2 := exists_w1p_value_ae_eq_Ioo_iff_integrableOn_deriv hu
  tfae_have 2 ↔ 3 := (memBV_Ioo_iff_integrableOn_deriv hu).symm
  tfae_finish

end OneDimEquiv

/-! ### Sharp continuous counterexample and positive witness on `(0, 1)` -/

section Counterexample

/-- Classical oscillating function `x ↦ x sin(1 / x)` extended by `0` at `x = 0`. It is continuous
on `ℝ` and `C¹` on `(0, 1)`, yet does not lie in `W^{1,1}(0, 1)` or `BV(0, 1)`. -/
def oscillatingSinInv (x : ℝ) : ℝ :=
  if x = 0 then 0 else x * Real.sin (1 / x)

/-- Definitional expansion of `TauCeti.oscillatingSinInv`. -/
theorem oscillatingSinInv_def (x : ℝ) :
    oscillatingSinInv x = if x = 0 then 0 else x * Real.sin (1 / x) := by
  rfl

/-- Value of `TauCeti.oscillatingSinInv` at `0`. -/
@[simp, grind =]
theorem oscillatingSinInv_zero : oscillatingSinInv 0 = 0 := by
  simp [oscillatingSinInv_def]

/-- Evaluation of `TauCeti.oscillatingSinInv` away from `0`. -/
@[simp]
theorem oscillatingSinInv_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    oscillatingSinInv x = x * Real.sin (1 / x) := by
  simp [oscillatingSinInv_def, hx]

/-- `TauCeti.oscillatingSinInv` is continuous on all of `ℝ`. -/
theorem continuous_oscillatingSinInv : Continuous oscillatingSinInv := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x = 0
  · subst hx
    rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨ε, hε, fun y hy ↦ ?_⟩
    rw [Real.dist_eq, oscillatingSinInv_zero, sub_zero]
    rw [Real.dist_eq, sub_zero] at hy
    by_cases hy0 : y = 0
    · simpa [hy0] using hε
    · rw [oscillatingSinInv_of_ne_zero hy0, abs_mul]
      calc
        |y| * |Real.sin (1 / y)| ≤ |y| * 1 :=
          mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (abs_nonneg y)
        _ = |y| := mul_one _
        _ < ε := hy
  · have hcont : ContinuousAt (fun y : ℝ ↦ y * Real.sin (1 / y)) x :=
      continuousAt_id.mul
        (Real.continuous_sin.continuousAt.comp (continuousAt_const.div continuousAt_id hx))
    refine hcont.congr ?_
    filter_upwards [isOpen_ne.mem_nhds hx] with y hy
    exact (oscillatingSinInv_of_ne_zero hy).symm

/-- `TauCeti.oscillatingSinInv` is continuously differentiable on `(0, 1)`. -/
theorem contDiffOn_oscillatingSinInv : ContDiffOn ℝ 1 oscillatingSinInv (Ioo 0 1) := by
  have hne : ∀ x ∈ Ioo (0 : ℝ) 1, x ≠ 0 := fun _ hx ↦ hx.1.ne'
  have h1 : ContDiffOn ℝ 1 (fun x : ℝ ↦ x * Real.sin (1 / x)) (Ioo 0 1) :=
    contDiffOn_id.mul (Real.contDiff_sin.comp_contDiffOn (contDiffOn_const.div contDiffOn_id hne))
  exact h1.congr fun x hx ↦ oscillatingSinInv_of_ne_zero (hne x hx)

/-- The derivative of `TauCeti.oscillatingSinInv` is not integrable on `(0, 1)`. -/
theorem not_integrableOn_deriv_oscillatingSinInv :
    ¬ IntegrableOn (deriv oscillatingSinInv) (Ioo 0 1) volume := by
  intro hdu
  let a : ℕ → ℝ := fun k ↦ 1 / (2 * Real.pi * (k + 1 : ℝ) + Real.pi / 2)
  let b : ℕ → ℝ := fun k ↦ 1 / (2 * Real.pi * (k + 1 : ℝ))
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi4 : Real.pi < 4 := Real.pi_lt_four
  have ha_pos (k : ℕ) : 0 < a k := by dsimp [a]; positivity
  have hab (k : ℕ) : a k < b k := by
    dsimp [a, b]
    exact one_div_lt_one_div_of_lt (by positivity) (by linarith)
  have hb_lt (k : ℕ) : b k < 1 := by
    dsimp [b]
    have hgt : 1 < 2 * Real.pi * (k + 1 : ℝ) := by
      have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      nlinarith
    exact (div_lt_one (by linarith)).mpr hgt
  have hIcc_sub (k : ℕ) : Icc (a k) (b k) ⊆ Ioo 0 1 := fun x hx ↦
    ⟨lt_of_lt_of_le (ha_pos k) hx.1, lt_of_le_of_lt hx.2 (hb_lt k)⟩
  have hIoc_sub (k : ℕ) : Ioc (a k) (b k) ⊆ Ioo 0 1 := Ioc_subset_Icc_self.trans (hIcc_sub k)
  have hdisj : Pairwise fun j k ↦ Disjoint (Ioc (a j) (b j)) (Ioc (a k) (b k)) := by
    have hlt {j k : ℕ} (hjk : j < k) : b k < a j := by
      have hjk' : (j : ℝ) + 1 ≤ k := by exact_mod_cast hjk
      dsimp [a, b]
      exact one_div_lt_one_div_of_lt (by positivity) (by nlinarith)
    intro j k hjk
    rw [Set.disjoint_iff]
    rintro x ⟨hxj, hxk⟩
    rcases lt_trichotomy j k with h | rfl | h
    · linarith [hlt h, hxj.1, hxk.2]
    · exact hjk rfl
    · linarith [hlt h, hxk.1, hxj.2]
  have hu_ak (k : ℕ) : oscillatingSinInv (a k) = a k := by
    rw [oscillatingSinInv_of_ne_zero (ha_pos k).ne']
    have hinv : 1 / a k = Real.pi / 2 + ((k + 1 : ℕ) : ℝ) * (2 * Real.pi) := by
      dsimp [a]; rw [one_div_one_div]; push_cast; ring
    rw [hinv, Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two, mul_one]
  have hu_bk (k : ℕ) : oscillatingSinInv (b k) = 0 := by
    rw [oscillatingSinInv_of_ne_zero ((ha_pos k).trans (hab k)).ne']
    have hinv : 1 / b k = 0 + ((k + 1 : ℕ) : ℝ) * (2 * Real.pi) := by
      dsimp [b]; rw [one_div_one_div]; push_cast; ring
    rw [hinv, Real.sin_add_nat_mul_two_pi, Real.sin_zero, mul_zero]
  have hterm (k : ℕ) :
      (1 / 10 : ℝ) * (1 / ((k : ℝ) + 1)) ≤ ∫ t in Ioc (a k) (b k), ‖deriv oscillatingSinInv t‖ := by
    have hftc : ∫ t in (a k)..(b k), deriv oscillatingSinInv t =
        oscillatingSinInv (b k) - oscillatingSinInv (a k) := by
      refine intervalIntegral.integral_deriv_eq_sub (fun t ht ↦ ?_) ?_
      · rw [uIcc_of_le (hab k).le] at ht
        have ht' : t ∈ Ioo 0 1 := hIcc_sub k ht
        exact ((contDiffOn_oscillatingSinInv t ht').contDiffAt
          (Ioo_mem_nhds ht'.1 ht'.2)).differentiableAt one_ne_zero
      · apply ContinuousOn.intervalIntegrable
        rw [uIcc_of_le (hab k).le]
        exact (contDiffOn_oscillatingSinInv.continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl).mono
          (hIcc_sub k)
    rw [hu_bk k, hu_ak k, zero_sub] at hftc
    have hak_le : a k ≤ ∫ t in Ioc (a k) (b k), ‖deriv oscillatingSinInv t‖ := by
      calc
        a k = ‖-a k‖ := by rw [norm_neg, Real.norm_of_nonneg (ha_pos k).le]
        _ = ‖∫ t in (a k)..(b k), deriv oscillatingSinInv t‖ := by rw [hftc]
        _ ≤ ∫ t in Ι (a k) (b k), ‖deriv oscillatingSinInv t‖ :=
          intervalIntegral.norm_integral_le_integral_norm_uIoc
        _ = ∫ t in Ioc (a k) (b k), ‖deriv oscillatingSinInv t‖ := by rw [uIoc_of_le (hab k).le]
    have hlow : (1 / 10 : ℝ) * (1 / ((k : ℝ) + 1)) ≤ a k := by
      dsimp [a]
      rw [one_div_mul_one_div]
      refine one_div_le_one_div_of_le (by positivity) ?_
      have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      nlinarith
    exact hlow.trans hak_le
  have hsum_le (N : ℕ) :
      ∑ k ∈ Finset.range N, (1 / ((k : ℝ) + 1)) ≤
        10 * ∫ t in Ioo 0 1, ‖deriv oscillatingSinInv t‖ := by
    have h1 : (1 / 10 : ℝ) * ∑ k ∈ Finset.range N, (1 / ((k : ℝ) + 1)) ≤
        ∑ k ∈ Finset.range N, ∫ t in Ioc (a k) (b k), ‖deriv oscillatingSinInv t‖ := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun k _ ↦ hterm k
    have h2 : (∑ k ∈ Finset.range N, ∫ t in Ioc (a k) (b k), ‖deriv oscillatingSinInv t‖) =
        ∫ t in (⋃ k ∈ Finset.range N, Ioc (a k) (b k)), ‖deriv oscillatingSinInv t‖ :=
      (integral_biUnion_finset (Finset.range N) (fun _ _ ↦ measurableSet_Ioc)
        (hdisj.set_pairwise _) (fun k _ ↦ IntegrableOn.mono_set hdu.norm (hIoc_sub k))).symm
    have h3 : (∫ t in (⋃ k ∈ Finset.range N, Ioc (a k) (b k)), ‖deriv oscillatingSinInv t‖) ≤
        ∫ t in Ioo 0 1, ‖deriv oscillatingSinInv t‖ := by
      refine setIntegral_mono_set hdu.norm (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      refine Eventually.of_forall fun t ht ↦ ?_
      rcases mem_iUnion₂.mp ht with ⟨k, _, htk⟩
      exact hIoc_sub k htk
    linarith
  obtain ⟨N, hN⟩ := (tendsto_atTop.mp Real.tendsto_sum_range_one_div_nat_succ_atTop
    (10 * (∫ t in Ioo 0 1, ‖deriv oscillatingSinInv t‖) + 1)).exists
  linarith [hsum_le N]

/-- `TauCeti.oscillatingSinInv` does not belong to `BV(0, 1)`. -/
theorem not_memBV_oscillatingSinInv :
    ¬ MemBV volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ oscillatingSinInv := by
  rw [memBV_Ioo_iff_integrableOn_deriv contDiffOn_oscillatingSinInv]
  exact not_integrableOn_deriv_oscillatingSinInv

/-- `TauCeti.oscillatingSinInv` does not represent any element of `W^{1,1}(0, 1)`. -/
theorem not_exists_w1p_oscillatingSinInv :
    ¬ ∃ w : W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 1,
        W1p.value w =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] oscillatingSinInv := by
  rw [exists_w1p_value_ae_eq_Ioo_iff_integrableOn_deriv contDiffOn_oscillatingSinInv]
  exact not_integrableOn_deriv_oscillatingSinInv

/-- Positive witness: the identity function belongs to `BV(0, 1)`. -/
theorem memBV_id_Ioo : MemBV volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ (id : ℝ → ℝ) := by
  rw [memBV_Ioo_iff_integrableOn_deriv contDiffOn_id]
  have hderiv : deriv (id : ℝ → ℝ) = fun _ ↦ 1 := by ext x; simp
  rw [hderiv]
  exact integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)

/-- Positive witness: the identity function represents an element of `W^{1,1}(0, 1)`. -/
theorem exists_w1p_value_ae_eq_id_Ioo :
    ∃ w : W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 1,
      W1p.value w =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] (id : ℝ → ℝ) :=
  (exists_w1p_value_ae_eq_Ioo_iff_memBV contDiffOn_id).mpr memBV_id_Ioo

end Counterexample

end TauCeti
