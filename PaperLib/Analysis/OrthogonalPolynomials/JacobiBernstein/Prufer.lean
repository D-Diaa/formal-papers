module

public import PaperLib.Analysis.OrthogonalPolynomials.Jacobi
public import PaperLib.Analysis.SpecialFunctions.Bessel
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import PaperLib.Analysis.SpecialFunctions.HankelLargeArg
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Liouville–Prüfer Infrastructure for the Chow–Gatteschi–Wong Inequality

Internal analytical machinery supporting
`PaperLib.Analysis.OrthogonalPolynomials.JacobiBernstein`: barrier and inverse-function lemmas,
general Liouville–Prüfer derivative identities, the Jacobi and Bessel Liouville normal forms with
Sonin energy monotonicity, the algebraic curvature comparison between the Jacobi and Bessel
potentials, and small-argument asymptotic packages as `t → 0⁺`.
-/

public section

noncomputable section

open Filter Set Real
open scoped Nat Topology

namespace Polynomial.JacobiBernstein

section BarrierAndInverseHelpers

private lemma tendsto_slope_nhdsLT {f : ℝ → ℝ} {f' x₀ : ℝ} (h : HasDerivAt f f' x₀) :
    Tendsto (fun y ↦ (f y - f x₀) / (y - x₀)) (𝓝[<] x₀) (𝓝 f') :=
  ((hasDerivAt_iff_tendsto_slope.mp h).mono_left
    (nhdsWithin_mono x₀ fun _ hy ↦ ne_of_lt hy)).congr fun _ ↦ by simp [slope_def_field]

private lemma tendsto_slope_nhdsGT {f : ℝ → ℝ} {f' x₀ : ℝ} (h : HasDerivAt f f' x₀) :
    Tendsto (fun y ↦ (f y - f x₀) / (y - x₀)) (𝓝[>] x₀) (𝓝 f') :=
  ((hasDerivAt_iff_tendsto_slope.mp h).mono_left
    (nhdsWithin_mono x₀ fun _ hy ↦ ne_of_gt hy)).congr fun _ ↦ by simp [slope_def_field]

lemma neg_on_Ioc_of_first_crossing {f : ℝ → ℝ} {a b : ℝ}
    (hcont : ContinuousOn f (Icc a b)) (ha : f a < 0)
    (hbar : ∀ x ∈ Ioc a b, f x = 0 → ∃ f' < 0, HasDerivAt f f' x) :
    ∀ x ∈ Ioc a b, f x < 0 := by
  intro x hx; by_contra hge; push Not at hge
  let S : Set ℝ := {y ∈ Icc a b | 0 ≤ f y}
  have hSclosed : IsClosed S := hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hSbdd : BddBelow S := ⟨a, fun y hy ↦ hy.1.1⟩
  set x₀ := sInf S
  have hx₀S : x₀ ∈ S := hSclosed.csInf_mem ⟨x, ⟨hx.1.le, hx.2⟩, hge⟩ hSbdd
  have hx₀_gt : a < x₀ := lt_of_le_of_ne hx₀S.1.1 fun h ↦ by linarith [h ▸ hx₀S.2]
  have hlt_left : ∀ y ∈ Ico a x₀, f y < 0 := fun y hy ↦ by
    by_contra hny; push Not at hny
    exact not_lt_of_ge (csInf_le hSbdd ⟨⟨hy.1, hy.2.le.trans hx₀S.1.2⟩, hny⟩) hy.2
  have hx₀_le : f x₀ ≤ 0 := by
    have htend : Tendsto f (𝓝[<] x₀) (𝓝 (f x₀)) :=
      (hcont.continuousWithinAt hx₀S.1).tendsto.mono_left <| nhdsWithin_le_iff.mpr <| by
        filter_upwards [Ioo_mem_nhdsLT hx₀_gt] with y hy
        exact ⟨hy.1.le, hy.2.le.trans hx₀S.1.2⟩
    exact le_of_tendsto htend <| by
      filter_upwards [Ioo_mem_nhdsLT hx₀_gt] with y hy; exact (hlt_left y ⟨hy.1.le, hy.2⟩).le
  have hx₀_eq : f x₀ = 0 := le_antisymm hx₀_le hx₀S.2
  obtain ⟨f', hf'neg, hderiv⟩ := hbar x₀ ⟨hx₀_gt, hx₀S.1.2⟩ hx₀_eq
  obtain ⟨y, hy_neg, hy_mem⟩ :=
    (((tendsto_slope_nhdsLT hderiv).eventually (Iio_mem_nhds hf'neg)).and
      (show ∀ᶠ y in 𝓝[<] x₀, y ∈ Ioo a x₀ from Ioo_mem_nhdsLT hx₀_gt)).exists
  rw [hx₀_eq, sub_zero, div_lt_iff_of_neg (sub_neg.mpr hy_mem.2), zero_mul] at hy_neg
  exact not_lt_of_gt hy_neg (hlt_left y ⟨hy_mem.1.le, hy_mem.2⟩)

lemma neg_on_Ioc_of_first_crossing_le {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hcont : ContinuousOn f (Icc a b)) (ha : f a ≤ 0)
    (hbar : ∀ x ∈ Icc a b, f x = 0 → ∃ f' < 0, HasDerivAt f f' x) :
    ∀ x ∈ Ioc a b, f x < 0 := by
  rcases ha.lt_or_eq with hlt | heq
  · exact neg_on_Ioc_of_first_crossing hcont hlt fun x hx hfx ↦ hbar x ⟨hx.1.le, hx.2⟩ hfx
  · obtain ⟨f', hf'neg, hderiv⟩ := hbar a ⟨le_rfl, hab.le⟩ heq
    have hev_neg : ∀ᶠ y in 𝓝[>] a, f y < 0 := by
      filter_upwards [(tendsto_slope_nhdsGT hderiv).eventually (Iio_mem_nhds hf'neg),
        self_mem_nhdsWithin] with y hy hya
      rw [heq, sub_zero, div_lt_iff₀ (sub_pos.mpr hya), zero_mul] at hy; exact hy
    intro x hx
    obtain ⟨a', ha'_neg, ha'_mem⟩ :=
      (hev_neg.and (show ∀ᶠ y in 𝓝[>] a, y ∈ Ioo a x from Ioo_mem_nhdsGT hx.1)).exists
    exact neg_on_Ioc_of_first_crossing (hcont.mono (Icc_subset_Icc ha'_mem.1.le hx.2)) ha'_neg
      (fun z hz hfz ↦ hbar z ⟨ha'_mem.1.le.trans hz.1.le, hz.2.trans hx.2⟩ hfz)
      x ⟨ha'_mem.2, le_rfl⟩

lemma nonpos_on_Icc_of_pos_deriv_neg {W : ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hcont : ContinuousOn W (Icc 0 δ)) (hW0 : W 0 = 0)
    (hneg : ∀ x ∈ Ioc 0 δ, 0 < W x → ∃ W' < 0, HasDerivAt W W' x) :
    ∀ x ∈ Icc 0 δ, W x ≤ 0 := by
  obtain ⟨x₀, hx₀mem, hx₀max⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hδ.le) hcont
  intro x hx; refine (hx₀max hx).trans ?_; by_contra hpos; push Not at hpos
  have hx₀_pos : 0 < x₀ := lt_of_le_of_ne hx₀mem.1 fun h ↦ by linarith [h ▸ hW0]
  obtain ⟨W', hW'neg, hderiv⟩ := hneg x₀ ⟨hx₀_pos, hx₀mem.2⟩ hpos
  have hev : ∀ᶠ y in 𝓝[<] x₀, 0 ≤ (W y - W x₀) / (y - x₀) := by
    filter_upwards [Ioo_mem_nhdsLT hx₀_pos] with y hy
    exact div_nonneg_of_nonpos (sub_nonpos.mpr (hx₀max ⟨hy.1.le, hy.2.le.trans hx₀mem.2⟩))
      (sub_neg.mpr hy.2).le
  linarith [ge_of_tendsto (tendsto_slope_nhdsLT hderiv) hev]

lemma exists_inv_strictMonoOn_open {f f' : ℝ → ℝ} {s t : Set ℝ}
    (hs_open : IsOpen s) (hs_conv : Convex ℝ s) (ht_open : IsOpen t)
    (hderiv : ∀ x ∈ s, HasDerivAt f (f' x) x) (hpos : ∀ x ∈ s, 0 < f' x)
    (hmaps : MapsTo f s t) (hsurj : ∀ y ∈ t, ∃ x ∈ s, f x = y) :
    ∃ g : ℝ → ℝ, (∀ y ∈ t, g y ∈ s) ∧ (∀ y ∈ t, f (g y) = y) ∧ (∀ x ∈ s, g (f x) = x) ∧
      StrictMonoOn g t ∧ (∀ y ∈ t, HasDerivAt g (f' (g y))⁻¹ y) := by
  have hmono : StrictMonoOn f s :=
    strictMonoOn_of_deriv_pos hs_conv (fun x hx ↦ (hderiv x hx).continuousAt.continuousWithinAt)
      fun x hx ↦ by rw [hs_open.interior_eq] at hx; rw [(hderiv x hx).deriv]; exact hpos x hx
  classical
  let g : ℝ → ℝ := fun y ↦ if hy : y ∈ t then (hsurj y hy).choose else 0
  have hg_mem : ∀ y ∈ t, g y ∈ s := fun y hy ↦ by
    simp only [g, hy, ↓reduceDIte]; exact (hsurj y hy).choose_spec.1
  have hfg : ∀ y ∈ t, f (g y) = y := fun y hy ↦ by
    simp only [g, hy, ↓reduceDIte]; exact (hsurj y hy).choose_spec.2
  have hgf : ∀ x ∈ s, g (f x) = x := fun x hx ↦
    hmono.injOn (hg_mem (f x) (hmaps hx)) hx (hfg (f x) (hmaps hx))
  have hg_mono : StrictMonoOn g t := fun y₁ hy₁ y₂ hy₂ hlt ↦ by
    by_contra hge; push Not at hge
    have := hmono.monotoneOn (hg_mem y₂ hy₂) (hg_mem y₁ hy₁) hge
    rw [hfg y₂ hy₂, hfg y₁ hy₁] at this; linarith
  have hg_cont : ∀ y ∈ t, ContinuousAt g y := fun y hy ↦ by
    rw [ContinuousAt, tendsto_order]
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hs_open (g y) (hg_mem y hy)
    refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
    · let u : ℝ := (max a (g y - δ / 2) + g y) / 2
      have hu_lt : u < g y := by
        dsimp only [u]; linarith [max_lt ha (by linarith : g y - δ / 2 < g y)]
      have hu_mem : u ∈ s := hball <| by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        exact ⟨by dsimp only [u]; linarith [le_max_right a (g y - δ / 2)], by linarith⟩
      have hfu : f u < y := by rw [← hfg y hy]; exact hmono hu_mem (hg_mem y hy) hu_lt
      filter_upwards [ht_open.mem_nhds hy, Ioi_mem_nhds hfu] with y' hy' hlt
      exact (show a < u by dsimp only [u]; linarith [le_max_left a (g y - δ / 2)]).trans
        (show u < g y' by rw [← hgf u hu_mem]; exact hg_mono (hmaps hu_mem) hy' hlt)
    · let v : ℝ := (g y + min b (g y + δ / 2)) / 2
      have hv_gt : g y < v := by
        dsimp only [v]; linarith [lt_min hb (by linarith : g y < g y + δ / 2)]
      have hv_mem : v ∈ s := hball <| by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        exact ⟨by linarith, by dsimp only [v]; linarith [min_le_right b (g y + δ / 2)]⟩
      have hfv : y < f v := by rw [← hfg y hy]; exact hmono (hg_mem y hy) hv_mem hv_gt
      filter_upwards [ht_open.mem_nhds hy, Iio_mem_nhds hfv] with y' hy' hlt
      exact (show g y' < v by rw [← hgf v hv_mem]; exact hg_mono hy' (hmaps hv_mem) hlt).trans
        (show v < b by dsimp only [v]; linarith [min_le_left b (g y + δ / 2)])
  exact ⟨g, hg_mem, hfg, hgf, hg_mono, fun y hy ↦
    (hderiv (g y) (hg_mem y hy)).of_local_left_inverse (hg_cont y hy) (hpos (g y) (hg_mem y hy)).ne'
      (Filter.eventually_of_mem (ht_open.mem_nhds hy) fun y' hy' ↦ hfg y' hy')⟩

lemma tendsto_inv_nhdsGT_zero {f g : ℝ → ℝ} {s t : Set ℝ} {y₀ : ℝ}
    (hs_pos : ∀ x ∈ s, 0 < x) (hmem : ∀ y ∈ t, g y ∈ s) (hgf : ∀ x ∈ s, g (f x) = x)
    (hg_mono : StrictMonoOn g t) (ht_ev : ∀ᶠ y in 𝓝[>] y₀, y ∈ t)
    (hsmall : ∀ ε > 0, ∃ x ∈ s, x < ε ∧ y₀ < f x ∧ f x ∈ t) :
    Tendsto g (𝓝[>] y₀) (𝓝[>] 0) := by
  rw [tendsto_nhdsWithin_iff]
  refine ⟨Metric.tendsto_nhds.mpr fun ε hε ↦ ?_, ht_ev.mono fun y hy ↦ hs_pos (g y) (hmem y hy)⟩
  obtain ⟨x, hxs, hxε, hfx_gt, hfxt⟩ := hsmall ε hε
  filter_upwards [ht_ev, Ioo_mem_nhdsGT hfx_gt] with y hy hlt
  have hgx : g y < x := by rw [← hgf x hxs]; exact hg_mono hy hfxt hlt.2
  rw [Real.dist_eq, sub_zero, abs_of_pos (hs_pos (g y) (hmem y hy))]; exact hgx.trans hxε

end BarrierAndInverseHelpers

section GeneralLiouvillePrufer

lemma hasDerivAt_soninEnergy {y y' F F' : ℝ → ℝ} {t : ℝ}
    (hy : HasDerivAt y (y' t) t) (hy' : HasDerivAt y' (-F t * y t) t)
    (hF : HasDerivAt F (F' t) t) (hFpos : 0 < F t) :
    HasDerivAt (fun τ ↦ y τ ^ 2 + y' τ ^ 2 / F τ) (-F' t / F t ^ 2 * y' t ^ 2) t := by
  refine ((hy.pow 2).add ((hy'.pow 2).div hF hFpos.ne')).congr_deriv ?_
  dsimp only [Pi.pow_apply]; field_simp [hFpos.ne']; ring

lemma hasDerivAt_kappa {F F' F'' : ℝ → ℝ} {t : ℝ}
    (hF : HasDerivAt F (F' t) t) (hF' : HasDerivAt F' (F'' t) t) (hFpos : 0 < F t) :
    HasDerivAt (fun τ ↦ -F' τ / (F τ * Real.sqrt (F τ)))
      ((-F'' t * F t + (3 / 2 : ℝ) * F' t ^ 2) / (F t ^ 2 * Real.sqrt (F t))) t := by
  have hsqrt : HasDerivAt (fun τ ↦ Real.sqrt (F τ)) (F' t / (2 * Real.sqrt (F t))) t :=
    (hF.sqrt hFpos.ne').congr_deriv (by ring)
  refine (hF'.neg.div (hF.mul hsqrt)
    (mul_ne_zero hFpos.ne' (sqrt_pos.mpr hFpos).ne')).congr_deriv ?_
  dsimp only [Pi.mul_apply, Pi.neg_apply]
  field_simp [hFpos.ne', (sqrt_pos.mpr hFpos).ne']; rw [sq_sqrt hFpos.le]; ring

private lemma kappa_deriv_div_sqrt_eq {F F' F'' : ℝ} (hFpos : 0 < F) :
    ((-F'' * F + (3 / 2 : ℝ) * F' ^ 2) / (F ^ 2 * Real.sqrt F)) / Real.sqrt F =
      -F'' / F ^ 2 + (3 / 2 : ℝ) * (-F' / (F * Real.sqrt F)) ^ 2 := by
  field_simp [hFpos.ne', (sqrt_pos.mpr hFpos).ne']; rw [sq_sqrt hFpos.le]; ring

lemma hasDerivAt_prufer_coords {y y' F F' : ℝ → ℝ} {t : ℝ}
    (hy : HasDerivAt y (y' t) t) (hy' : HasDerivAt y' (-F t * y t) t)
    (hF : HasDerivAt F (F' t) t) (hFpos : 0 < F t)
    (hEpos : 0 < y t ^ 2 + y' t ^ 2 / F t) :
    let E : ℝ → ℝ := fun τ ↦ y τ ^ 2 + y' τ ^ 2 / F τ
    let R : ℝ → ℝ := fun τ ↦ Real.sqrt (E τ)
    let κ : ℝ → ℝ := fun τ ↦ -F' τ / (F τ * Real.sqrt (F τ))
    let X : ℝ → ℝ := fun τ ↦ y' τ / (Real.sqrt (F τ) * R τ)
    let Y : ℝ → ℝ := fun τ ↦ y τ / R τ
    let spd : ℝ → ℝ := fun τ ↦ Real.sqrt (F τ) * (1 - (1 / 2 : ℝ) * κ τ * X τ * Y τ)
    HasDerivAt (fun τ ↦ Real.log (R τ)) ((1 / 2 : ℝ) * κ t * Real.sqrt (F t) * X t ^ 2) t ∧
    HasDerivAt X (-spd t * Y t) t ∧ HasDerivAt Y (spd t * X t) t := by
  intro E R κ X Y spd
  have hR : HasDerivAt R ((-F' t / F t ^ 2 * y' t ^ 2) / (2 * R t)) t :=
    ((hasDerivAt_soninEnergy hy hy' hF hFpos).sqrt hEpos.ne').congr_deriv (by ring)
  have hRpos : 0 < R t := sqrt_pos.mpr hEpos
  have hsFpos : 0 < Real.sqrt (F t) := sqrt_pos.mpr hFpos
  have hsqF : Real.sqrt (F t) ^ 2 = F t := sq_sqrt hFpos.le
  have hlogR : HasDerivAt (fun τ ↦ Real.log (R τ))
      ((1 / 2 : ℝ) * κ t * Real.sqrt (F t) * X t ^ 2) t := by
    refine (hR.log hRpos.ne').congr_deriv ?_
    dsimp only [κ, X]; field_simp [hFpos.ne', hsFpos.ne', hRpos.ne']; rw [hsqF]; ring
  have hsF : HasDerivAt (fun τ ↦ Real.sqrt (F τ)) (F' t / (2 * Real.sqrt (F t))) t :=
    (hF.sqrt hFpos.ne').congr_deriv (by ring)
  have hX : HasDerivAt X (-spd t * Y t) t := by
    refine (hy'.div (hsF.mul hR) (mul_ne_zero hsFpos.ne' hRpos.ne')).congr_deriv ?_
    dsimp only [spd, κ, X, Y, Pi.mul_apply]; field_simp [hFpos.ne', hsFpos.ne', hRpos.ne']
    have hEeq : y t ^ 2 * F t + y' t ^ 2 = F t * R t ^ 2 := by
      have h1 : E t * F t = y t ^ 2 * F t + y' t ^ 2 := by dsimp only [E]; field_simp [hFpos.ne']
      linarith [congrArg (· * F t) (sq_sqrt hEpos.le), h1]
    rw [hsqF]; linear_combination F t * y' t * F' t * hEeq
  have hY : HasDerivAt Y (spd t * X t) t := by
    refine (hy.div hR hRpos.ne').congr_deriv ?_
    dsimp only [spd, κ, X, Y]; field_simp [hFpos.ne', hsFpos.ne', hRpos.ne']; rw [hsqF]; ring
  exact ⟨hlogR, hX, hY⟩

lemma prufer_cos_sin_eq_of_deriv {X Y spd phi : ℝ → ℝ} {s : Set ℝ} (hs : Convex ℝ s)
    {t₁ : ℝ} (ht₁ : t₁ ∈ s) (hunit : ∀ t ∈ s, X t ^ 2 + Y t ^ 2 = 1)
    (hX : ∀ t ∈ s, HasDerivAt X (-spd t * Y t) t) (hY : ∀ t ∈ s, HasDerivAt Y (spd t * X t) t)
    (hphi : ∀ t ∈ s, HasDerivAt phi (spd t) t)
    (hinitX : X t₁ = Real.cos (phi t₁)) (hinitY : Y t₁ = Real.sin (phi t₁)) :
    ∀ t ∈ s, X t = Real.cos (phi t) ∧ Y t = Real.sin (phi t) := by
  let C : ℝ → ℝ := fun t ↦ X t * Real.cos (phi t) + Y t * Real.sin (phi t)
  have hC_deriv : ∀ t ∈ s, HasDerivAt C 0 t := fun t ht ↦
    (((hX t ht).mul (hphi t ht).cos).add ((hY t ht).mul (hphi t ht).sin)).congr_deriv (by ring)
  have hC_mono : MonotoneOn C s :=
    monotoneOn_of_deriv_nonneg hs (fun τ hτ ↦ (hC_deriv τ hτ).continuousAt.continuousWithinAt)
      (fun τ hτ ↦ (hC_deriv τ (interior_subset hτ)).differentiableAt.differentiableWithinAt)
      fun τ hτ ↦ by rw [(hC_deriv τ (interior_subset hτ)).deriv]
  have hC_anti : AntitoneOn C s :=
    antitoneOn_of_deriv_nonpos hs (fun τ hτ ↦ (hC_deriv τ hτ).continuousAt.continuousWithinAt)
      (fun τ hτ ↦ (hC_deriv τ (interior_subset hτ)).differentiableAt.differentiableWithinAt)
      fun τ hτ ↦ by rw [(hC_deriv τ (interior_subset hτ)).deriv]
  have hC_const : ∀ t ∈ s, C t = C t₁ := fun t ht ↦ by
    rcases le_total t t₁ with h | h
    · exact le_antisymm (hC_mono ht ht₁ h) (hC_anti ht ht₁ h)
    · exact le_antisymm (hC_anti ht₁ ht h) (hC_mono ht₁ ht h)
  have hCt₁ : C t₁ = 1 := by
    dsimp only [C]; rw [hinitX, hinitY, ← sq, ← sq]; exact cos_sq_add_sin_sq (phi t₁)
  intro t ht
  have hsum : (X t - Real.cos (phi t)) ^ 2 + (Y t - Real.sin (phi t)) ^ 2 = 0 := by
    nlinarith [hunit t ht, cos_sq_add_sin_sq (phi t), (hC_const t ht).trans hCt₁]
  exact ⟨sub_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (Y t - Real.sin (phi t))])),
    sub_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (X t - Real.cos (phi t))]))⟩

end GeneralLiouvillePrufer


section JacobiLiouville

/-- Liouville normal-form potential `Φ(θ) = N² + A / (4 sin²(θ / 2)) + B / (4 cos²(θ / 2))` for
Jacobi polynomials. -/
@[expose] def jacPhi (N A B t : ℝ) : ℝ :=
  N ^ 2 + A / (4 * Real.sin (t / 2) ^ 2) + B / (4 * Real.cos (t / 2) ^ 2)

/-- First derivative `Φ'(θ)` of the Jacobi Liouville potential `jacPhi`. -/
@[expose] def jacPhiDeriv (A B t : ℝ) : ℝ :=
  -A * Real.cos (t / 2) / (4 * Real.sin (t / 2) ^ 3) +
    B * Real.sin (t / 2) / (4 * Real.cos (t / 2) ^ 3)

/-- Second derivative `Φ''(θ)` of the Jacobi Liouville potential `jacPhi`. -/
@[expose] def jacPhiDeriv2 (A B t : ℝ) : ℝ :=
  A * (2 * Real.cos (t / 2) ^ 2 + 1) / (8 * Real.sin (t / 2) ^ 4) +
    B * (2 * Real.sin (t / 2) ^ 2 + 1) / (8 * Real.cos (t / 2) ^ 4)

/-- Unique minimum `θ₀ = 2 arctan((A / B)^(1 / 4))` of the Jacobi Liouville potential `jacPhi` on
`(0, π)`. -/
@[expose] def jacTheta0 (A B : ℝ) : ℝ := 2 * Real.arctan ((A / B) ^ (1 / 4 : ℝ))

private lemma sin_half_pos_of_mem_Ioo {t : ℝ} (ht : t ∈ Ioo 0 π) : 0 < Real.sin (t / 2) :=
  Real.sin_pos_of_pos_of_lt_pi (half_pos ht.1) (by linarith [ht.2, Real.pi_pos])

private lemma cos_half_pos_of_mem_Ioo {t : ℝ} (ht : t ∈ Ioo 0 π) : 0 < Real.cos (t / 2) :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1, Real.pi_pos], by linarith [ht.2]⟩

private lemma hasDerivAt_sin_half (t : ℝ) :
    HasDerivAt (fun τ ↦ Real.sin (τ / 2)) (Real.cos (t / 2) * (1 / 2)) t :=
  (((hasDerivAt_id' t).div_const 2).sin).congr_deriv (by ring)

private lemma hasDerivAt_cos_half (t : ℝ) :
    HasDerivAt (fun τ ↦ Real.cos (τ / 2)) (-Real.sin (t / 2) * (1 / 2)) t :=
  (((hasDerivAt_id' t).div_const 2).cos).congr_deriv (by ring)

lemma jacPhi_pos {N A B t : ℝ} (hA : 0 < A) (hB : 0 < B) (ht : t ∈ Ioo 0 π) :
    0 < jacPhi N A B t := by
  have hs := sin_half_pos_of_mem_Ioo ht; have hc := cos_half_pos_of_mem_Ioo ht
  dsimp only [jacPhi]; positivity

lemma hasDerivAt_jacPhi (N A B : ℝ) {t : ℝ} (ht : t ∈ Ioo 0 π) :
    HasDerivAt (jacPhi N A B) (jacPhiDeriv A B t) t := by
  have hs := (sin_half_pos_of_mem_Ioo ht).ne'; have hc := (cos_half_pos_of_mem_Ioo ht).ne'
  have hd1 := (hasDerivAt_const t A).div (((hasDerivAt_sin_half t).pow 2).const_mul 4)
    (mul_ne_zero (by norm_num) (pow_ne_zero 2 hs))
  have hd2 := (hasDerivAt_const t B).div (((hasDerivAt_cos_half t).pow 2).const_mul 4)
    (mul_ne_zero (by norm_num) (pow_ne_zero 2 hc))
  refine (((hasDerivAt_const t (N ^ 2)).add hd1).add hd2).congr_deriv ?_
  dsimp only [jacPhiDeriv, Pi.pow_apply, Pi.div_apply]; field_simp [hs, hc]; ring

lemma hasDerivAt_jacPhiDeriv (A B : ℝ) {t : ℝ} (ht : t ∈ Ioo 0 π) :
    HasDerivAt (jacPhiDeriv A B) (jacPhiDeriv2 A B t) t := by
  have hs := (sin_half_pos_of_mem_Ioo ht).ne'; have hc := (cos_half_pos_of_mem_Ioo ht).ne'
  have hd1 := ((hasDerivAt_cos_half t).const_mul (-A)).div
    (((hasDerivAt_sin_half t).pow 3).const_mul 4) (mul_ne_zero (by norm_num) (pow_ne_zero 3 hs))
  have hd2 := ((hasDerivAt_sin_half t).const_mul B).div
    (((hasDerivAt_cos_half t).pow 3).const_mul 4) (mul_ne_zero (by norm_num) (pow_ne_zero 3 hc))
  refine (hd1.add hd2).congr_deriv ?_
  dsimp only [jacPhiDeriv2, Pi.pow_apply, Pi.div_apply]
  have htr : Real.sin (t / 2) ^ 2 = 1 - Real.cos (t / 2) ^ 2 := by
    linarith [sin_sq_add_cos_sq (t / 2)]
  field_simp [hs, hc]
  rw [show Real.sin (t / 2) ^ 6 = (Real.sin (t / 2) ^ 2) ^ 3 by ring,
    show Real.sin (t / 2) ^ 4 = (Real.sin (t / 2) ^ 2) ^ 2 by ring, htr]; ring

lemma jacTheta0_mem_Ioo {A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    jacTheta0 A B ∈ Ioo 0 π :=
  ⟨mul_pos two_pos (arctan_pos.mpr (rpow_pos_of_pos (div_pos hA hB) _)),
    by dsimp only [jacTheta0]; linarith [arctan_lt_pi_div_two ((A / B) ^ (1 / 4 : ℝ))]⟩

lemma jacPhiDeriv_sign {A B t : ℝ} (hA : 0 < A) (hB : 0 < B) (ht : t ∈ Ioo 0 π) :
    (t < jacTheta0 A B → jacPhiDeriv A B t < 0) ∧ (t = jacTheta0 A B → jacPhiDeriv A B t = 0) ∧
    (jacTheta0 A B < t → 0 < jacPhiDeriv A B t) := by
  have hs := sin_half_pos_of_mem_Ioo ht; have hc := cos_half_pos_of_mem_Ioo ht
  have hrew : jacPhiDeriv A B t =
      (B * Real.tan (t / 2) ^ 4 - A) * Real.cos (t / 2) / (4 * Real.sin (t / 2) ^ 3) := by
    dsimp only [jacPhiDeriv]; rw [Real.tan_eq_sin_div_cos, div_pow]
    field_simp [hs.ne', hc.ne']; ring
  have hfac_pos : 0 < Real.cos (t / 2) / (4 * Real.sin (t / 2) ^ 3) := by positivity
  have htan0 : Real.tan (jacTheta0 A B / 2) = (A / B) ^ (1 / 4 : ℝ) := by
    dsimp only [jacTheta0]; rw [mul_div_cancel_left₀ _ two_ne_zero, Real.tan_arctan]
  have hpow4 : ((A / B) ^ (1 / 4 : ℝ)) ^ 4 = A / B := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (div_pos hA hB).le]; norm_num
  have htan_pos : 0 < Real.tan (t / 2) := by rw [Real.tan_eq_sin_div_cos]; positivity
  have htan0_pos : 0 < Real.tan (jacTheta0 A B / 2) := by
    rw [htan0]; exact rpow_pos_of_pos (div_pos hA hB) _
  have hθ0 := jacTheta0_mem_Ioo hA hB
  refine ⟨fun hlt ↦ ?_, fun heq ↦ ?_, fun hgt ↦ ?_⟩
  · have htlt : Real.tan (t / 2) < Real.tan (jacTheta0 A B / 2) :=
      strictMonoOn_tan ⟨by linarith [ht.1, Real.pi_pos], by linarith [ht.2]⟩
        ⟨by linarith [hθ0.1, Real.pi_pos], by linarith [hθ0.2]⟩ (by linarith)
    have h4lt : Real.tan (t / 2) ^ 4 < A / B := by
      calc Real.tan (t / 2) ^ 4 < Real.tan (jacTheta0 A B / 2) ^ 4 := by gcongr
        _ = A / B := by rw [htan0, hpow4]
    rw [hrew, mul_div_assoc]
    exact mul_neg_of_neg_of_pos (by linarith [(lt_div_iff₀ hB).mp h4lt]) hfac_pos
  · rw [hrew, heq, htan0, hpow4, mul_div_cancel₀ _ hB.ne', sub_self, zero_mul, zero_div]
  · have htgt : Real.tan (jacTheta0 A B / 2) < Real.tan (t / 2) :=
      strictMonoOn_tan ⟨by linarith [hθ0.1, Real.pi_pos], by linarith [hθ0.2]⟩
        ⟨by linarith [ht.1, Real.pi_pos], by linarith [ht.2]⟩ (by linarith)
    have h4gt : A / B < Real.tan (t / 2) ^ 4 := by
      calc A / B = Real.tan (jacTheta0 A B / 2) ^ 4 := by rw [htan0, hpow4]
        _ < Real.tan (t / 2) ^ 4 := by gcongr
    rw [hrew, mul_div_assoc]
    exact mul_pos (by linarith [(div_lt_iff₀ hB).mp h4gt]) hfac_pos

private lemma jacPhiDeriv2_cube_gt {A B t : ℝ} (hA : 0 < A) (hB : 0 < B)
    (ht : t ∈ Ioo 0 (jacTheta0 A B)) :
    (27 / (2 * A)) * (-jacPhiDeriv A B t) ^ 4 < jacPhiDeriv2 A B t ^ 3 := by
  have htπ : t ∈ Ioo 0 π := ⟨ht.1, ht.2.trans (jacTheta0_mem_Ioo hA hB).2⟩
  have hs := sin_half_pos_of_mem_Ioo htπ; have hc := cos_half_pos_of_mem_Ioo htπ
  have hneg : 0 < -jacPhiDeriv A B t := neg_pos.mpr ((jacPhiDeriv_sign hA hB htπ).1 ht.2)
  have hneg_eq : -jacPhiDeriv A B t = A * Real.cos (t / 2) / (4 * Real.sin (t / 2) ^ 3) -
      B * Real.sin (t / 2) / (4 * Real.cos (t / 2) ^ 3) := by dsimp only [jacPhiDeriv]; ring
  have h1 : -jacPhiDeriv A B t < A * Real.cos (t / 2) / (4 * Real.sin (t / 2) ^ 3) := by
    have : 0 < B * Real.sin (t / 2) / (4 * Real.cos (t / 2) ^ 3) := by positivity
    linarith
  have h2 : A * (2 * Real.cos (t / 2) ^ 2 + 1) / (8 * Real.sin (t / 2) ^ 4) <
      jacPhiDeriv2 A B t := by
    dsimp only [jacPhiDeriv2]
    have : 0 < B * (2 * Real.sin (t / 2) ^ 2 + 1) / (8 * Real.cos (t / 2) ^ 4) := by positivity
    linarith
  have hmir : 27 * Real.cos (t / 2) ^ 4 < (2 * Real.cos (t / 2) ^ 2 + 1) ^ 3 := by
    have hid : (2 * Real.cos (t / 2) ^ 2 + 1) ^ 3 - 27 * Real.cos (t / 2) ^ 4 =
        (1 - Real.cos (t / 2) ^ 2) ^ 2 * (1 + 8 * Real.cos (t / 2) ^ 2) := by ring
    rw [show 1 - Real.cos (t / 2) ^ 2 = Real.sin (t / 2) ^ 2 by
      linarith [sin_sq_add_cos_sq (t / 2)]] at hid
    have : 0 < (Real.sin (t / 2) ^ 2) ^ 2 * (1 + 8 * Real.cos (t / 2) ^ 2) := by positivity
    linarith
  calc (27 / (2 * A)) * (-jacPhiDeriv A B t) ^ 4
      < (27 / (2 * A)) * (A * Real.cos (t / 2) / (4 * Real.sin (t / 2) ^ 3)) ^ 4 := by gcongr
    _ = A ^ 3 * (27 * Real.cos (t / 2) ^ 4) / (512 * Real.sin (t / 2) ^ 12) := by
        field_simp [hA.ne', hs.ne']; ring
    _ < A ^ 3 * (2 * Real.cos (t / 2) ^ 2 + 1) ^ 3 / (512 * Real.sin (t / 2) ^ 12) := by gcongr
    _ = (A * (2 * Real.cos (t / 2) ^ 2 + 1) / (8 * Real.sin (t / 2) ^ 4)) ^ 3 := by
        field_simp [hs.ne']; ring
    _ < jacPhiDeriv2 A B t ^ 3 := by gcongr

lemma jacKappa_bounds {N A B t : ℝ} (hA : 0 < A) (hB : 0 < B)
    (ht : t ∈ Ioo 0 (jacTheta0 A B)) :
    0 < -jacPhiDeriv A B t / (jacPhi N A B t * Real.sqrt (jacPhi N A B t)) ∧
    -jacPhiDeriv A B t / (jacPhi N A B t * Real.sqrt (jacPhi N A B t)) < 2 / Real.sqrt A := by
  have htπ : t ∈ Ioo 0 π := ⟨ht.1, ht.2.trans (jacTheta0_mem_Ioo hA hB).2⟩
  have hs := sin_half_pos_of_mem_Ioo htπ; have hc := cos_half_pos_of_mem_Ioo htπ
  have hΦ := jacPhi_pos (N := N) hA hB htπ
  have hneg : 0 < -jacPhiDeriv A B t := neg_pos.mpr ((jacPhiDeriv_sign hA hB htπ).1 ht.2)
  refine ⟨by positivity, ?_⟩
  have hnum : -jacPhiDeriv A B t < A / (4 * Real.sin (t / 2) ^ 3) := by
    have hc1 : Real.cos (t / 2) < 1 := by nlinarith [sin_sq_add_cos_sq (t / 2), sq_pos_of_pos hs]
    have hneg_eq : -jacPhiDeriv A B t = A * Real.cos (t / 2) / (4 * Real.sin (t / 2) ^ 3) -
        B * Real.sin (t / 2) / (4 * Real.cos (t / 2) ^ 3) := by dsimp only [jacPhiDeriv]; ring
    have hBterm : 0 < B * Real.sin (t / 2) / (4 * Real.cos (t / 2) ^ 3) := by positivity
    have hAterm : A * Real.cos (t / 2) / (4 * Real.sin (t / 2) ^ 3) <
        A / (4 * Real.sin (t / 2) ^ 3) := by
      rw [div_lt_div_iff_of_pos_right (by positivity)]; nlinarith
    linarith
  have hden : A / (4 * Real.sin (t / 2) ^ 2) < jacPhi N A B t := by
    dsimp only [jacPhi]; have : 0 < B / (4 * Real.cos (t / 2) ^ 2) := by positivity
    nlinarith [sq_nonneg N]
  have hden_pos : 0 < A / (4 * Real.sin (t / 2) ^ 2) := by positivity
  have hden3 : A / (4 * Real.sin (t / 2) ^ 2) * Real.sqrt (A / (4 * Real.sin (t / 2) ^ 2)) <
      jacPhi N A B t * Real.sqrt (jacPhi N A B t) :=
    mul_lt_mul'' hden (Real.sqrt_lt_sqrt hden_pos.le hden) hden_pos.le (Real.sqrt_nonneg _)
  have hsimp : (A / (4 * Real.sin (t / 2) ^ 3)) /
      (A / (4 * Real.sin (t / 2) ^ 2) * Real.sqrt (A / (4 * Real.sin (t / 2) ^ 2))) =
      2 / Real.sqrt A := by
    have hsq : Real.sqrt (A / (4 * Real.sin (t / 2) ^ 2)) =
        Real.sqrt A / (2 * Real.sin (t / 2)) := by
      rw [Real.sqrt_div hA.le,
        show (4 : ℝ) * Real.sin (t / 2) ^ 2 = (2 * Real.sin (t / 2)) ^ 2 by ring,
        Real.sqrt_sq (by positivity)]
    rw [hsq]; field_simp [hA.ne', hs.ne', (sqrt_pos.mpr hA).ne']
  calc -jacPhiDeriv A B t / (jacPhi N A B t * Real.sqrt (jacPhi N A B t))
      < (A / (4 * Real.sin (t / 2) ^ 3)) /
          (jacPhi N A B t * Real.sqrt (jacPhi N A B t)) := by gcongr
    _ < (A / (4 * Real.sin (t / 2) ^ 3)) /
          (A / (4 * Real.sin (t / 2) ^ 2) * Real.sqrt (A / (4 * Real.sin (t / 2) ^ 2))) :=
        div_lt_div_of_pos_left (by positivity) (by positivity) hden3
    _ = 2 / Real.sqrt A := hsimp

lemma jacKappaDeriv_neg {N A B t : ℝ} (hA : 0 < A) (hB : 0 < B)
    (ht : t ∈ Ioo 0 (jacTheta0 A B)) :
    (-jacPhiDeriv2 A B t * jacPhi N A B t + (3 / 2 : ℝ) * jacPhiDeriv A B t ^ 2) /
      (jacPhi N A B t ^ 2 * Real.sqrt (jacPhi N A B t)) < 0 := by
  have htπ : t ∈ Ioo 0 π := ⟨ht.1, ht.2.trans (jacTheta0_mem_Ioo hA hB).2⟩
  have hΦ := jacPhi_pos (N := N) hA hB htπ
  obtain ⟨hκpos, hκlt⟩ := jacKappa_bounds (N := N) hA hB ht
  have hmir := jacPhiDeriv2_cube_gt hA hB ht
  set κ := -jacPhiDeriv A B t / (jacPhi N A B t * Real.sqrt (jacPhi N A B t))
  suffices hslope : -jacPhiDeriv2 A B t / jacPhi N A B t ^ 2 + (3 / 2 : ℝ) * κ ^ 2 < 0 by
    rw [← kappa_deriv_div_sqrt_eq (F := jacPhi N A B t) (F' := jacPhiDeriv A B t)
      (F'' := jacPhiDeriv2 A B t) hΦ] at hslope
    exact (div_neg_iff.mp hslope).elim (fun h ↦ absurd h.2 (not_lt_of_ge (Real.sqrt_nonneg _)))
      fun h ↦ h.1
  have hcube : ((3 / 2 : ℝ) * κ ^ 2) ^ 3 < (jacPhiDeriv2 A B t / jacPhi N A B t ^ 2) ^ 3 := by
    have hκ2 : κ ^ 2 < 4 / A := by
      have hsq : κ ^ 2 < (2 / Real.sqrt A) ^ 2 := pow_lt_pow_left₀ hκlt hκpos.le two_ne_zero
      rwa [show (2 / Real.sqrt A) ^ 2 = 4 / A by rw [div_pow, sq_sqrt hA.le]; norm_num] at hsq
    have hκ4_eq : κ ^ 4 = (-jacPhiDeriv A B t) ^ 4 / jacPhi N A B t ^ 6 := by
      dsimp only [κ]
      rw [div_pow, mul_pow, show Real.sqrt (jacPhi N A B t) ^ 4 = jacPhi N A B t ^ 2 by
        rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_sqrt hΦ.le]]; ring
    calc ((3 / 2 : ℝ) * κ ^ 2) ^ 3 = (27 / 8 : ℝ) * κ ^ 4 * κ ^ 2 := by ring
      _ < (27 / 8 : ℝ) * κ ^ 4 * (4 / A) := by gcongr
      _ = (27 / (2 * A)) * (-jacPhiDeriv A B t) ^ 4 / jacPhi N A B t ^ 6 := by
          rw [hκ4_eq]; field_simp [hA.ne']; ring
      _ < jacPhiDeriv2 A B t ^ 3 / jacPhi N A B t ^ 6 := by gcongr
      _ = (jacPhiDeriv2 A B t / jacPhi N A B t ^ 2) ^ 3 := by rw [div_pow]; ring
  have hΦ2_pos : 0 ≤ jacPhiDeriv2 A B t / jacPhi N A B t ^ 2 := by
    have hs := sin_half_pos_of_mem_Ioo htπ; have hc := cos_half_pos_of_mem_Ioo htπ
    dsimp only [jacPhiDeriv2]; positivity
  by_contra hge; push Not at hge
  have hle : jacPhiDeriv2 A B t / jacPhi N A B t ^ 2 ≤ (3 / 2 : ℝ) * κ ^ 2 := by
    rw [neg_div] at hge; linarith
  linarith [pow_le_pow_left₀ hΦ2_pos hle 3]

/-- Liouville-normalized Jacobi function `u(θ) = sin^(α + 1 / 2)(θ / 2) cos^(β + 1 / 2)(θ / 2)
P_n^{(α, β)}(cos θ)`. -/
@[expose] def jacU (α β : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  Real.sin (t / 2) ^ (α + 1 / 2) * Real.cos (t / 2) ^ (β + 1 / 2) *
    (jacobiPoly ℝ α β n).eval (Real.cos t)

/-- First derivative `u'(θ)` of the Liouville-normalized Jacobi function `jacU`. -/
@[expose] def jacUDeriv (α β : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  Real.sin (t / 2) ^ (α + 1 / 2) * Real.cos (t / 2) ^ (β + 1 / 2) *
    (((α + 1 / 2) / 2 * (Real.cos (t / 2) / Real.sin (t / 2)) -
      (β + 1 / 2) / 2 * (Real.sin (t / 2) / Real.cos (t / 2))) *
      (jacobiPoly ℝ α β n).eval (Real.cos t) -
      Real.sin t * (jacobiPoly ℝ α β n).derivative.eval (Real.cos t))

lemma hasDerivAt_jacU_and_ode (α β : ℝ) (n : ℕ) {t : ℝ} (ht : t ∈ Ioo 0 π) :
    HasDerivAt (jacU α β n) (jacUDeriv α β n t) t ∧
    HasDerivAt (jacUDeriv α β n)
      (-jacPhi ((n : ℝ) + (α + β + 1) / 2) (1 / 4 - α ^ 2) (1 / 4 - β ^ 2) t * jacU α β n t) t := by
  have hs := sin_half_pos_of_mem_Ioo ht; have hc := cos_half_pos_of_mem_Ioo ht
  set P := jacobiPoly ℝ α β n
  let w : ℝ → ℝ := fun τ ↦ Real.sin (τ / 2) ^ (α + 1 / 2) * Real.cos (τ / 2) ^ (β + 1 / 2)
  let g : ℝ → ℝ := fun τ ↦
    (α + 1 / 2) / 2 * (Real.cos (τ / 2) / Real.sin (τ / 2)) -
      (β + 1 / 2) / 2 * (Real.sin (τ / 2) / Real.cos (τ / 2))
  have hw : HasDerivAt w (w t * g t) t := by
    refine (((hasDerivAt_sin_half t).rpow_const (p := α + 1 / 2) (Or.inl hs.ne')).mul
      ((hasDerivAt_cos_half t).rpow_const (p := β + 1 / 2) (Or.inl hc.ne'))).congr_deriv ?_
    dsimp only [w, g]; rw [Real.rpow_sub_one hs.ne', Real.rpow_sub_one hc.ne']
    field_simp [hs.ne', hc.ne']; ring
  have hP0 : HasDerivAt (fun τ ↦ P.eval (Real.cos τ))
      (-Real.sin t * P.derivative.eval (Real.cos t)) t :=
    ((P.hasDerivAt (Real.cos t)).comp t (Real.hasDerivAt_cos t)).congr_deriv (by ring)
  have hu1 : HasDerivAt (jacU α β n) (jacUDeriv α β n t) t :=
    (hw.mul hP0).congr_deriv (by dsimp only [jacUDeriv, w, g, P]; ring)
  have hsin_sq : Real.sin (t / 2) ^ 2 = 1 - Real.cos (t / 2) ^ 2 := by
    linarith [sin_sq_add_cos_sq (t / 2)]
  have hg : HasDerivAt g
      (-(α + 1 / 2) / (4 * Real.sin (t / 2) ^ 2) - (β + 1 / 2) / (4 * Real.cos (t / 2) ^ 2)) t := by
    refine ((((hasDerivAt_cos_half t).div (hasDerivAt_sin_half t) hs.ne').const_mul
      ((α + 1 / 2) / 2)).sub (((hasDerivAt_sin_half t).div (hasDerivAt_cos_half t) hc.ne').const_mul
      ((β + 1 / 2) / 2))).congr_deriv ?_
    field_simp [hs.ne', hc.ne']; rw [hsin_sq]; ring
  have hP1 : HasDerivAt (fun τ ↦ P.derivative.eval (Real.cos τ))
      (-Real.sin t * P.derivative.derivative.eval (Real.cos t)) t :=
    ((P.derivative.hasDerivAt (Real.cos t)).comp t (Real.hasDerivAt_cos t)).congr_deriv (by ring)
  have hu2 : HasDerivAt (jacUDeriv α β n)
      (-jacPhi ((n : ℝ) + (α + β + 1) / 2) (1 / 4 - α ^ 2) (1 / 4 - β ^ 2) t * jacU α β n t) t := by
    refine (hw.mul ((hg.mul hP0).sub ((Real.hasDerivAt_sin t).mul hP1))).congr_deriv ?_
    have hode := congrArg (Polynomial.eval (Real.cos t)) (jacobiPoly_ode ℝ α β n)
    simp only [eval_add, eval_mul, eval_sub, eval_one, eval_pow, eval_X, eval_C, eval_zero] at hode
    have hsin2 : Real.sin t = 2 * Real.sin (t / 2) * Real.cos (t / 2) := by
      conv_lhs => rw [show t = 2 * (t / 2) by ring]
      exact Real.sin_two_mul (t / 2)
    have hcos2 : Real.cos t = Real.cos (t / 2) ^ 2 - Real.sin (t / 2) ^ 2 := by
      conv_lhs => rw [show t = 2 * (t / 2) by ring]
      exact Real.cos_two_mul' (t / 2)
    have h1mc : 1 - Real.cos t ^ 2 = Real.sin t ^ 2 := by linarith [sin_sq_add_cos_sq t]
    have hg_sin : 2 * g t * Real.sin t + Real.cos t = -(β - α - (α + β + 2) * Real.cos t) := by
      dsimp only [g]; rw [hsin2, hcos2]; field_simp [hs.ne', hc.ne']; rw [hsin_sq]; ring
    have hP_elim : Real.sin t ^ 2 * P.derivative.derivative.eval (Real.cos t) -
        (2 * g t * Real.sin t + Real.cos t) * P.derivative.eval (Real.cos t) =
        -((n : ℝ) * ((n : ℝ) + α + β + 1)) * P.eval (Real.cos t) := by
      rw [← h1mc, hg_sin]; linarith [hode]
    have hg_sq : (-(α + 1 / 2) / (4 * Real.sin (t / 2) ^ 2) -
        (β + 1 / 2) / (4 * Real.cos (t / 2) ^ 2)) + g t ^ 2 -
        (n : ℝ) * ((n : ℝ) + α + β + 1) =
        -jacPhi ((n : ℝ) + (α + β + 1) / 2) (1 / 4 - α ^ 2) (1 / 4 - β ^ 2) t := by
      dsimp only [g, jacPhi]; field_simp [hs.ne', hc.ne']; rw [hsin_sq]; ring
    dsimp only [jacU, Pi.mul_apply, Pi.sub_apply]
    linear_combination w t * hP_elim + w t * P.eval (Real.cos t) * hg_sq
  exact ⟨hu1, hu2⟩


lemma jac_soninEnergy_le_theta0 {α β : ℝ} (hα₁ : -1 / 2 < α) (hα₂ : α < 1 / 2)
    (hβ₁ : -1 / 2 < β) (hβ₂ : β < 1 / 2) (n : ℕ) {θ : ℝ} (hθ : θ ∈ Ioo 0 π) :
    let A := 1 / 4 - α ^ 2
    let B := 1 / 4 - β ^ 2
    let N := (n : ℝ) + (α + β + 1) / 2
    let θ₀ := jacTheta0 A B
    jacU α β n θ ^ 2 + jacUDeriv α β n θ ^ 2 / jacPhi N A B θ ≤
      jacU α β n θ₀ ^ 2 + jacUDeriv α β n θ₀ ^ 2 / jacPhi N A B θ₀ := by
  intro A B N θ₀
  have hA : 0 < A := by dsimp only [A]; nlinarith
  have hB : 0 < B := by dsimp only [B]; nlinarith
  have hθ₀ : θ₀ ∈ Ioo 0 π := jacTheta0_mem_Ioo hA hB
  let Eu : ℝ → ℝ := fun t ↦ jacU α β n t ^ 2 + jacUDeriv α β n t ^ 2 / jacPhi N A B t
  have hEd : ∀ t ∈ Ioo 0 π, HasDerivAt Eu (-jacPhiDeriv A B t / jacPhi N A B t ^ 2 *
      jacUDeriv α β n t ^ 2) t := fun t ht ↦
    hasDerivAt_soninEnergy (hasDerivAt_jacU_and_ode α β n ht).1
      (hasDerivAt_jacU_and_ode α β n ht).2 (hasDerivAt_jacPhi N A B ht) (jacPhi_pos hA hB ht)
  rcases le_total θ θ₀ with hle | hge
  · exact monotoneOn_of_deriv_nonneg (convex_Ioc 0 θ₀)
      (fun t ht ↦ (hEd t ⟨ht.1, ht.2.trans_lt hθ₀.2⟩).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hEd t ⟨(interior_subset ht).1,
        (interior_subset ht).2.trans_lt hθ₀.2⟩).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by
        have ht' : t ∈ Ioo 0 θ₀ := by simpa [interior_Ioc] using ht
        rw [(hEd t ⟨ht'.1, ht'.2.trans hθ₀.2⟩).deriv]
        exact mul_nonneg (div_nonneg (neg_pos.mpr
          ((jacPhiDeriv_sign hA hB ⟨ht'.1, ht'.2.trans hθ₀.2⟩).1 ht'.2)).le (sq_nonneg _))
          (sq_nonneg _))
      ⟨hθ.1, hle⟩ ⟨hθ₀.1, le_rfl⟩ hle
  · exact antitoneOn_of_deriv_nonpos (convex_Ico θ₀ π)
      (fun t ht ↦ (hEd t ⟨hθ₀.1.trans_le ht.1, ht.2⟩).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hEd t ⟨hθ₀.1.trans_le (interior_subset ht).1,
        (interior_subset ht).2⟩).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by
        have ht' : t ∈ Ioo θ₀ π := by simpa [interior_Ico] using ht
        rw [(hEd t ⟨hθ₀.1.trans ht'.1, ht'.2⟩).deriv]
        exact mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg
          (neg_nonpos.mpr ((jacPhiDeriv_sign hA hB ⟨hθ₀.1.trans ht'.1, ht'.2⟩).2.2 ht'.1).le)
          (sq_nonneg _)) (sq_nonneg _))
      ⟨le_rfl, hθ₀.2⟩ ⟨hge, hθ.2⟩ hge

@[simp] lemma jacTheta0_self {A : ℝ} (hA : 0 < A) : jacTheta0 A A = π / 2 := by
  simp only [jacTheta0, div_self hA.ne', Real.one_rpow, Real.arctan_one]; ring

@[simp] lemma jacPhi_pi_sub (N A B t : ℝ) : jacPhi N A B (π - t) = jacPhi N B A t := by
  dsimp only [jacPhi]
  rw [show (π - t) / 2 = π / 2 - t / 2 by ring, Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub]
  ring

@[simp] lemma jacU_zero {α β : ℝ} (hα : -1 / 2 < α) (n : ℕ) : jacU α β n 0 = 0 := by
  simp only [jacU, zero_div, Real.sin_zero, Real.zero_rpow (by linarith : α + 1 / 2 ≠ 0), zero_mul]

@[simp] lemma jacU_pi {α β : ℝ} (hβ : -1 / 2 < β) (n : ℕ) : jacU α β n π = 0 := by
  simp only [jacU, Real.cos_pi_div_two, Real.zero_rpow (by linarith : β + 1 / 2 ≠ 0),
    mul_zero, zero_mul]

@[simp] lemma jacU_pi_sub (α β : ℝ) (n : ℕ) (t : ℝ) :
    jacU α β n (π - t) = (-1 : ℝ) ^ n * jacU β α n t := by
  dsimp only [jacU]
  rw [show (π - t) / 2 = π / 2 - t / 2 by ring, Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub,
    Real.cos_pi_sub, jacobiPoly_eval_neg]
  ring

end JacobiLiouville

section BesselModel

/-- Bessel Liouville normal-form potential `Ψ(s) = N² + A / s²` on `(0, ∞)`. -/
@[expose] def besPsi (N A s : ℝ) : ℝ := N ^ 2 + A / s ^ 2

/-- First derivative `Ψ'(s) = -2 A / s³` of the Bessel Liouville potential `besPsi`. -/
@[expose] def besPsiDeriv (A s : ℝ) : ℝ := -2 * A / s ^ 3

/-- Second derivative `Ψ''(s) = 6 A / s⁴` of the Bessel Liouville potential `besPsi`. -/
@[expose] def besPsiDeriv2 (A s : ℝ) : ℝ := 6 * A / s ^ 4

/-- Rescaled Bessel comparison function `v(s) = c √s J_α(N s)` on `(0, ∞)`. -/
@[expose] def besV (α c N s : ℝ) : ℝ := c * Real.sqrt s * Real.besselJ α (N * s)

/-- First derivative `v'(s)` of the rescaled Bessel comparison function `besV`. -/
@[expose] def besVDeriv (α c N s : ℝ) : ℝ :=
  c * Real.sqrt s * ((α + 1 / 2) / s * Real.besselJ α (N * s) - N * Real.besselJ (α + 1) (N * s))

lemma besPsi_pos {N A s : ℝ} (hA : 0 < A) (hs : 0 < s) : 0 < besPsi N A s := by
  dsimp only [besPsi]; positivity

lemma hasDerivAt_besPsi (N A : ℝ) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (besPsi N A) (besPsiDeriv A s) s :=
  ((hasDerivAt_const s (N ^ 2)).add
    ((hasDerivAt_const s A).div (hasDerivAt_pow 2 s) (pow_ne_zero 2 hs.ne'))).congr_deriv
    (by dsimp only [besPsiDeriv]; field_simp [hs.ne']; ring)

lemma hasDerivAt_besPsiDeriv (A : ℝ) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (besPsiDeriv A) (besPsiDeriv2 A s) s :=
  ((hasDerivAt_const s (-2 * A)).div (hasDerivAt_pow 3 s) (pow_ne_zero 3 hs.ne')).congr_deriv
    (by dsimp only [besPsiDeriv2]; field_simp [hs.ne']; ring)

lemma besKappa_bounds_and_deriv {N A s : ℝ} (hN : 0 < N) (hA : 0 < A) (hs : 0 < s) :
    0 < -besPsiDeriv A s / (besPsi N A s * Real.sqrt (besPsi N A s)) ∧
    -besPsiDeriv A s / (besPsi N A s * Real.sqrt (besPsi N A s)) < 2 / Real.sqrt A ∧
    (-besPsiDeriv2 A s * besPsi N A s + (3 / 2 : ℝ) * besPsiDeriv A s ^ 2) /
      (besPsi N A s ^ 2 * Real.sqrt (besPsi N A s)) < 0 := by
  have hΨ := besPsi_pos (N := N) hA hs
  have hneg : 0 < -besPsiDeriv A s := by
    rw [show -besPsiDeriv A s = 2 * A / s ^ 3 by dsimp only [besPsiDeriv]; ring]; positivity
  refine ⟨by positivity, ?_, ?_⟩
  · have hden : A / s ^ 2 < besPsi N A s := by dsimp only [besPsi]; linarith [sq_pos_of_pos hN]
    have hden3 : A / s ^ 2 * Real.sqrt (A / s ^ 2) < besPsi N A s * Real.sqrt (besPsi N A s) :=
      mul_lt_mul'' hden (Real.sqrt_lt_sqrt (by positivity) hden) (by positivity)
        (Real.sqrt_nonneg _)
    have hsimp : (2 * A / s ^ 3) / (A / s ^ 2 * Real.sqrt (A / s ^ 2)) = 2 / Real.sqrt A := by
      rw [Real.sqrt_div hA.le, Real.sqrt_sq hs.le]
      field_simp [hA.ne', hs.ne', (sqrt_pos.mpr hA).ne']
    rw [show -besPsiDeriv A s = 2 * A / s ^ 3 by dsimp only [besPsiDeriv]; ring, ← hsimp]
    exact div_lt_div_of_pos_left (by positivity) (by positivity) hden3
  · have hnum : -besPsiDeriv2 A s * besPsi N A s + (3 / 2 : ℝ) * besPsiDeriv A s ^ 2 =
        -6 * A * N ^ 2 / s ^ 4 := by
      dsimp only [besPsi, besPsiDeriv, besPsiDeriv2]; field_simp [hs.ne']; ring
    rw [hnum]
    exact div_neg_of_neg_of_pos
      (div_neg_of_neg_of_pos (by nlinarith [sq_pos_of_pos hN]) (by positivity)) (by positivity)

lemma jacKappaDeriv_div_sqrt_lt_besKappaDeriv_div_sqrt {N A B t s : ℝ}
    (hA : 0 < A) (hB : 0 < B) (ht : t ∈ Ioo 0 (jacTheta0 A B)) (hs : 0 < s)
    (heq : -jacPhiDeriv A B t / (jacPhi N A B t * Real.sqrt (jacPhi N A B t)) =
      -besPsiDeriv A s / (besPsi N A s * Real.sqrt (besPsi N A s))) :
    ((-jacPhiDeriv2 A B t * jacPhi N A B t + (3 / 2 : ℝ) * jacPhiDeriv A B t ^ 2) /
      (jacPhi N A B t ^ 2 * Real.sqrt (jacPhi N A B t))) / Real.sqrt (jacPhi N A B t) <
    ((-besPsiDeriv2 A s * besPsi N A s + (3 / 2 : ℝ) * besPsiDeriv A s ^ 2) /
      (besPsi N A s ^ 2 * Real.sqrt (besPsi N A s))) / Real.sqrt (besPsi N A s) := by
  have htπ : t ∈ Ioo 0 π := ⟨ht.1, ht.2.trans (jacTheta0_mem_Ioo hA hB).2⟩
  have hΦ := jacPhi_pos (N := N) hA hB htπ; have hΨ := besPsi_pos (N := N) hA hs
  rw [kappa_deriv_div_sqrt_eq hΦ, kappa_deriv_div_sqrt_eq hΨ, heq]
  have hcube_lt : (besPsiDeriv2 A s / besPsi N A s ^ 2) ^ 3 <
      (jacPhiDeriv2 A B t / jacPhi N A B t ^ 2) ^ 3 := by
    have hκ4_u : (-jacPhiDeriv A B t / (jacPhi N A B t * Real.sqrt (jacPhi N A B t))) ^ 4 =
        (-jacPhiDeriv A B t) ^ 4 / jacPhi N A B t ^ 6 := by
      rw [div_pow, mul_pow, show Real.sqrt (jacPhi N A B t) ^ 4 = jacPhi N A B t ^ 2 by
        rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_sqrt hΦ.le]]; ring
    have hκ4_v : (-besPsiDeriv A s / (besPsi N A s * Real.sqrt (besPsi N A s))) ^ 4 =
        (-besPsiDeriv A s) ^ 4 / besPsi N A s ^ 6 := by
      rw [div_pow, mul_pow, show Real.sqrt (besPsi N A s) ^ 4 = besPsi N A s ^ 2 by
        rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_sqrt hΨ.le]]; ring
    have hbes_eq : (besPsiDeriv2 A s / besPsi N A s ^ 2) ^ 3 =
        (27 / (2 * A)) * ((-besPsiDeriv A s) ^ 4 / besPsi N A s ^ 6) := by
      dsimp only [besPsiDeriv, besPsiDeriv2]; field_simp [hA.ne', hs.ne', hΨ.ne']; ring
    rw [hbes_eq, ← hκ4_v, ← heq, hκ4_u, ← mul_div_assoc, div_pow,
      show (jacPhi N A B t ^ 2) ^ 3 = jacPhi N A B t ^ 6 by ring]
    exact div_lt_div_of_pos_right (jacPhiDeriv2_cube_gt hA hB ht) (by positivity)
  have hpos_u : 0 ≤ jacPhiDeriv2 A B t / jacPhi N A B t ^ 2 := by
    have hsin := sin_half_pos_of_mem_Ioo htπ; have hcos := cos_half_pos_of_mem_Ioo htπ
    dsimp only [jacPhiDeriv2]; positivity
  by_contra hge; push Not at hge
  have hle : jacPhiDeriv2 A B t / jacPhi N A B t ^ 2 ≤ besPsiDeriv2 A s / besPsi N A s ^ 2 := by
    rw [show -jacPhiDeriv2 A B t / jacPhi N A B t ^ 2 =
        -(jacPhiDeriv2 A B t / jacPhi N A B t ^ 2) by ring,
      show -besPsiDeriv2 A s / besPsi N A s ^ 2 =
        -(besPsiDeriv2 A s / besPsi N A s ^ 2) by ring] at hge
    linarith
  linarith [pow_le_pow_left₀ hpos_u hle 3]

private lemma hasDerivAt_besselJ_add_one (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (Real.besselJ (ν + 1))
      (Real.besselJ ν x - (ν + 1) / x * Real.besselJ (ν + 1) x) x := by
  refine (Real.hasDerivAt_besselJ_div (ν + 1) hx).congr_deriv ?_
  have hrec := Real.two_mul_self_mul_besselJ (ν + 1) x
  rw [add_sub_cancel_right] at hrec ⊢; field_simp [hx.ne']; linear_combination hrec

lemma hasDerivAt_besV_and_ode (α c N : ℝ) (hN : 0 < N) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (besV α c N) (besVDeriv α c N s) s ∧
    HasDerivAt (besVDeriv α c N) (-besPsi N (1 / 4 - α ^ 2) s * besV α c N s) s := by
  have hNs : 0 < N * s := mul_pos hN hs
  have hsq : Real.sqrt s ^ 2 = s := sq_sqrt hs.le
  have hs_sq : 0 < Real.sqrt s := sqrt_pos.mpr hs
  have hsqrt : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt s)) s := Real.hasDerivAt_sqrt hs.ne'
  have hJ0 : HasDerivAt (fun τ ↦ Real.besselJ α (N * τ))
      ((α / (N * s) * Real.besselJ α (N * s) - Real.besselJ (α + 1) (N * s)) * N) s :=
    ((Real.hasDerivAt_besselJ α hNs).comp s ((hasDerivAt_id' s).const_mul N)).congr_deriv (by ring)
  have hJ1 : HasDerivAt (fun τ ↦ Real.besselJ (α + 1) (N * τ))
      ((Real.besselJ α (N * s) - (α + 1) / (N * s) * Real.besselJ (α + 1) (N * s)) * N) s :=
    ((hasDerivAt_besselJ_add_one α hNs).comp s
      ((hasDerivAt_id' s).const_mul N)).congr_deriv (by ring)
  have hv1 : HasDerivAt (besV α c N) (besVDeriv α c N s) s := by
    refine ((hsqrt.const_mul c).mul hJ0).congr_deriv ?_
    dsimp only [besVDeriv]; field_simp [hN.ne', hs.ne', hs_sq.ne']; rw [hsq]; ring
  have hterm1 := ((hasDerivAt_const s (α + 1 / 2)).div (hasDerivAt_id' s) hs.ne').mul hJ0
  have hv2 : HasDerivAt (besVDeriv α c N) (-besPsi N (1 / 4 - α ^ 2) s * besV α c N s) s := by
    refine ((hsqrt.const_mul c).mul (hterm1.sub (hJ1.const_mul N))).congr_deriv ?_
    dsimp only [besPsi, besV, Pi.sub_apply, Pi.mul_apply, Pi.div_apply]
    field_simp [hN.ne', hs.ne', hs_sq.ne']; rw [hsq]; ring
  exact ⟨hv1, hv2⟩

private lemma tendsto_sqrt_mul_besselJ_sub_cos {ν : ℝ} (hν : -1 / 2 < ν) :
    Tendsto (fun x : ℝ ↦ Real.sqrt x * Real.besselJ ν x -
      Real.sqrt (2 / π) * Real.cos (Real.hankelPhase ν x)) atTop (𝓝 0) := by
  obtain ⟨C, hC, hbd⟩ := Complex.exists_hankelAmplitude_sub_sum_le hν 1
  refine squeeze_zero_norm' ?_ (by
    simpa [Real.sqrt_div zero_le_two] using
      tendsto_inv_atTop_zero.const_mul (Real.sqrt (2 / π) * C))
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x (hx : 1 ≤ x)
  have hxpos : 0 < x := by linarith
  have h1 := hbd x hx
  simp only [Finset.range_one, Finset.sum_singleton, pow_zero, Real.hankelCoeff_zero,
    Complex.ofReal_one, Nat.cast_zero, neg_zero, zpow_zero, mul_one, Nat.cast_one,
    Real.rpow_neg_one] at h1
  have hsqrt : Real.sqrt x * Real.sqrt (2 / (π * x)) = Real.sqrt (2 / π) := by
    rw [← Real.sqrt_mul hxpos.le]; congr 1; field_simp [hxpos.ne']
  have hcos_eq : Real.cos (Real.hankelPhase ν x) =
      (Complex.exp (Complex.I * (Real.hankelPhase ν x : ℂ)) * (1 : ℂ)).re := by
    rw [mul_one, mul_comm Complex.I, Complex.exp_ofReal_mul_I_re]
  rw [Real.besselJ_eq_sqrt_mul_re_hankelAmplitude hν hxpos, ← mul_assoc, hsqrt, hcos_eq,
    ← mul_sub, ← Complex.sub_re, ← mul_sub, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (Real.sqrt_nonneg _)]
  have hre : |(Complex.exp (Complex.I * (Real.hankelPhase ν x : ℂ)) *
      (Complex.hankelAmplitude ν x - 1)).re| ≤ C * x⁻¹ :=
    (Complex.abs_re_le_norm _).trans <| by
      rw [norm_mul, Complex.norm_exp,
        show (Complex.I * (Real.hankelPhase ν x : ℂ)).re = 0 by simp, Real.exp_zero, one_mul]
      exact h1
  rw [← Real.sqrt_div zero_le_two]
  calc Real.sqrt (2 / π) * _ ≤ Real.sqrt (2 / π) * (C * x⁻¹) :=
        mul_le_mul_of_nonneg_left hre (Real.sqrt_nonneg _)
    _ = Real.sqrt (2 / π) * C * x⁻¹ := by ring

private lemma tendsto_sq_sub_sq_of_bounded {f g : ℝ → ℝ} {M : ℝ}
    (hlim : Tendsto (fun s ↦ f s - g s) atTop (𝓝 0)) (hg : ∀ s, |g s| ≤ M) :
    Tendsto (fun s ↦ f s ^ 2 - g s ^ 2) atTop (𝓝 0) := by
  refine squeeze_zero_norm' ?_ (by simpa using hlim.norm.const_mul (2 * M + 1))
  filter_upwards [hlim.eventually (Metric.ball_mem_nhds 0 zero_lt_one)] with s hs
  rw [Real.dist_eq, sub_zero] at hs
  have hf : |f s| ≤ M + 1 := by linarith [abs_sub_abs_le_abs_sub (f s) (g s), hg s]
  rw [Real.norm_eq_abs, sq_sub_sq, abs_mul]
  exact mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans (by linarith [hg s])) (abs_nonneg _)

lemma tendsto_besSoninEnergy_atTop {α c N A : ℝ} (hα : -1 / 2 < α) (hN : 0 < N)
    (hA : 0 < A) :
    Tendsto (fun s : ℝ ↦ besV α c N s ^ 2 + besVDeriv α c N s ^ 2 / besPsi N A s)
      atTop (𝓝 (2 * c ^ 2 / (π * N))) := by
  let K : ℝ := c * Real.sqrt (2 / (π * N))
  let θ : ℝ → ℝ := fun s ↦ Real.hankelPhase α (N * s)
  have hscale : Tendsto (fun s : ℝ ↦ N * s) atTop atTop := tendsto_id.const_mul_atTop hN
  have hv_lim : Tendsto (fun s : ℝ ↦ besV α c N s - K * Real.cos (θ s)) atTop (𝓝 0) := by
    have h0 := ((tendsto_sqrt_mul_besselJ_sub_cos hα).comp hscale).const_mul (c / Real.sqrt N)
    rw [mul_zero] at h0
    refine h0.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
    dsimp only [Function.comp_apply, besV, K, θ]
    rw [Real.sqrt_mul hN.le, Real.sqrt_div (by norm_num), Real.sqrt_div (by norm_num),
      Real.sqrt_mul Real.pi_pos.le]
    field_simp [(sqrt_pos.mpr hN).ne', (sqrt_pos.mpr Real.pi_pos).ne']
  have hvp_lim : Tendsto (fun s : ℝ ↦ besVDeriv α c N s / N - (-(K * Real.sin (θ s))))
      atTop (𝓝 0) := by
    have h1 := ((tendsto_sqrt_mul_besselJ_sub_cos (ν := α + 1) (by linarith)).comp hscale).const_mul
      (c / Real.sqrt N)
    rw [mul_zero] at h1
    have hphase (s : ℝ) : Real.cos (Real.hankelPhase (α + 1) (N * s)) = Real.sin (θ s) := by
      dsimp only [θ]; rw [← Real.cos_sub_pi_div_two]; congr 1
      rw [Real.hankelPhase_def, Real.hankelPhase_def]; ring
    have htail : Tendsto (fun s : ℝ ↦
        c * ((α + 1 / 2) / N) * (s⁻¹ * (Real.sqrt s * Real.besselJ α (N * s)))) atTop (𝓝 0) := by
      obtain ⟨C, hC, hbd⟩ := Real.exists_abs_besselJ_le_rpow_neg_half_of_hankel hα
      have hJbd : Tendsto (fun s : ℝ ↦ s⁻¹ * (Real.sqrt s * Real.besselJ α (N * s)))
          atTop (𝓝 0) := by
        refine squeeze_zero_norm' ?_
          (by simpa using tendsto_inv_atTop_zero.const_mul (C / Real.sqrt N))
        filter_upwards [eventually_ge_atTop (max 1 N⁻¹)] with s hs
        have hspos : 0 < s := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hs)
        have hNs1 : 1 ≤ N * s := by
          calc (1 : ℝ) = N * N⁻¹ := (mul_inv_cancel₀ hN.ne').symm
            _ ≤ N * s := mul_le_mul_of_nonneg_left ((le_max_right _ _).trans hs) hN.le
        have hb := hbd (N * s) hNs1
        rw [Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow, Real.sqrt_mul hN.le] at hb
        rw [Real.norm_eq_abs, abs_mul, abs_inv, abs_of_pos hspos, abs_mul,
          abs_of_nonneg (Real.sqrt_nonneg _)]
        calc s⁻¹ * (Real.sqrt s * |Real.besselJ α (N * s)|)
            ≤ s⁻¹ * (Real.sqrt s * (C * (Real.sqrt N * Real.sqrt s)⁻¹)) := by gcongr
          _ = C / Real.sqrt N * s⁻¹ := by
              field_simp [(sqrt_pos.mpr hN).ne', (sqrt_pos.mpr hspos).ne', hspos.ne']
      simpa using hJbd.const_mul (c * ((α + 1 / 2) / N))
    have hdiff := htail.sub h1; rw [sub_zero] at hdiff
    refine hdiff.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
    dsimp only [Function.comp_apply, besVDeriv, K]
    rw [hphase s, Real.sqrt_mul hN.le, Real.sqrt_div (by norm_num), Real.sqrt_div (by norm_num),
      Real.sqrt_mul Real.pi_pos.le]
    field_simp [hN.ne', hs.ne', (sqrt_pos.mpr hN).ne', (sqrt_pos.mpr Real.pi_pos).ne']; ring
  have hv_sq := tendsto_sq_sub_sq_of_bounded hv_lim fun s ↦ by
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)
  have hvp_sq := tendsto_sq_sub_sq_of_bounded hvp_lim fun s ↦ by
    rw [abs_neg, abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)
  have hsum : Tendsto (fun s : ℝ ↦ besV α c N s ^ 2 + (besVDeriv α c N s / N) ^ 2)
      atTop (𝓝 (2 * c ^ 2 / (π * N))) := by
    have hK2 : K ^ 2 = 2 * c ^ 2 / (π * N) := by
      dsimp only [K]; rw [mul_pow, sq_sqrt (by positivity)]; ring
    have h0 := (hv_sq.add hvp_sq).add_const (K ^ 2)
    rw [add_zero, zero_add, hK2] at h0
    exact h0.congr fun s ↦ by linear_combination -K ^ 2 * sin_sq_add_cos_sq (θ s) - hK2
  have hpsi_ratio : Tendsto (fun s : ℝ ↦ N ^ 2 / besPsi N A s - 1) atTop (𝓝 0) := by
    have hpsi : Tendsto (besPsi N A) atTop (𝓝 (N ^ 2)) := by
      unfold besPsi
      simpa using (tendsto_const_nhds (x := N ^ 2)).add
        (tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num : 2 ≠ 0)))
    have h1 := ((tendsto_const_nhds (x := N ^ 2)).div hpsi (sq_pos_of_pos hN).ne').sub_const 1
    rwa [div_self (sq_pos_of_pos hN).ne', sub_self] at h1
  have hcorr : Tendsto (fun s : ℝ ↦ (besVDeriv α c N s / N) ^ 2 * (N ^ 2 / besPsi N A s - 1))
      atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by simpa using hpsi_ratio.norm.const_mul ((|K| + 1) ^ 2))
    filter_upwards [hvp_lim.eventually (Metric.ball_mem_nhds 0 zero_lt_one)] with s hs
    change dist _ 0 < 1 at hs; rw [Real.dist_eq, sub_zero] at hs
    have h1 : |-(K * Real.sin (θ s))| ≤ |K| := by
      rw [abs_neg, abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)
    have h2 : |besVDeriv α c N s / N| ≤ |K| + 1 := by
      linarith [abs_sub_abs_le_abs_sub (besVDeriv α c N s / N) (-(K * Real.sin (θ s)))]
    rw [Real.norm_eq_abs, abs_mul, abs_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) h2 2) (abs_nonneg _)
  have htot := hsum.add hcorr; rw [add_zero] at htot
  refine htot.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
  have hΨne : besPsi N A s ≠ 0 := (besPsi_pos hA hs).ne'
  field_simp [hN.ne', hΨne]; ring


lemma bes_soninEnergy_le_lim {α c N : ℝ} (hα₁ : -1 / 2 < α) (hα₂ : α < 1 / 2)
    (hN : 0 < N) {s : ℝ} (hs : 0 < s) :
    besV α c N s ^ 2 + besVDeriv α c N s ^ 2 / besPsi N (1 / 4 - α ^ 2) s ≤
      2 * c ^ 2 / (π * N) := by
  have hA : 0 < 1 / 4 - α ^ 2 := by nlinarith
  let Ev : ℝ → ℝ := fun τ ↦ besV α c N τ ^ 2 + besVDeriv α c N τ ^ 2 / besPsi N (1 / 4 - α ^ 2) τ
  have hEv_mono : MonotoneOn Ev (Ioi 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ioi 0)
      (fun τ hτ ↦ (hasDerivAt_soninEnergy (hasDerivAt_besV_and_ode α c N hN hτ).1
        (hasDerivAt_besV_and_ode α c N hN hτ).2 (hasDerivAt_besPsi N (1 / 4 - α ^ 2) hτ)
        (besPsi_pos hA hτ)).continuousAt.continuousWithinAt)
      (fun τ hτ ↦ (hasDerivAt_soninEnergy
        (hasDerivAt_besV_and_ode α c N hN (interior_subset hτ)).1
        (hasDerivAt_besV_and_ode α c N hN (interior_subset hτ)).2
        (hasDerivAt_besPsi N (1 / 4 - α ^ 2) (interior_subset hτ))
        (besPsi_pos hA (interior_subset hτ))).differentiableAt.differentiableWithinAt)
      fun τ hτ ↦ by
        have hτ' : 0 < τ := interior_subset hτ
        rw [(hasDerivAt_soninEnergy (hasDerivAt_besV_and_ode α c N hN hτ').1
          (hasDerivAt_besV_and_ode α c N hN hτ').2 (hasDerivAt_besPsi N (1 / 4 - α ^ 2) hτ')
          (besPsi_pos hA hτ')).deriv]
        have hneg : 0 < -besPsiDeriv (1 / 4 - α ^ 2) τ := by
          dsimp only [besPsiDeriv]
          rw [show -(-2 * (1 / 4 - α ^ 2) / τ ^ 3) = 2 * (1 / 4 - α ^ 2) / τ ^ 3 by ring]
          positivity
        exact mul_nonneg (div_nonneg hneg.le (sq_nonneg _)) (sq_nonneg _)
  exact ge_of_tendsto (tendsto_besSoninEnergy_atTop hα₁ hN hA)
    (Filter.eventually_of_mem (eventually_ge_atTop s) fun τ hτ ↦ hEv_mono hs (hs.trans_le hτ) hτ)

end BesselModel

section SmallArgumentAsymptotics

private lemma nonneg_on_Ici_of_deriv {f f' : ℝ → ℝ} (hf : ∀ u, HasDerivAt f (f' u) u)
    (hf0 : f 0 = 0) (hpos : ∀ u ≥ 0, 0 ≤ f' u) : ∀ y ≥ 0, 0 ≤ f y := fun y hy ↦ by
  have hm : MonotoneOn f (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) (fun u _ ↦ (hf u).continuousAt.continuousWithinAt)
      (fun u _ ↦ (hf u).differentiableAt.differentiableWithinAt)
      fun u hu ↦ by rw [(hf u).deriv]; exact hpos u (interior_subset hu)
  linarith [hm self_mem_Ici hy hy]

private lemma sin_cos_taylor_bounds {y : ℝ} (hy : 0 ≤ y) :
    y - y ^ 3 / 6 ≤ Real.sin y ∧ Real.cos y ≤ 1 - y ^ 2 / 2 + y ^ 4 / 24 ∧
    Real.sin y ≤ y - y ^ 3 / 6 + y ^ 5 / 120 := by
  have h1 : ∀ t ≥ 0, 0 ≤ Real.sin t - (t - t ^ 3 / 6) :=
    nonneg_on_Ici_of_deriv (f' := fun u ↦ Real.cos u - (1 - u ^ 2 / 2))
      (fun u ↦ ((Real.hasDerivAt_sin u).sub
        ((hasDerivAt_id u).sub ((hasDerivAt_pow 3 u).div_const 6))).congr_deriv (by ring))
      (by norm_num) (fun u _ ↦ by linarith [Real.one_sub_sq_div_two_le_cos (x := u)])
  have h2 : ∀ t ≥ 0, 0 ≤ (1 - t ^ 2 / 2 + t ^ 4 / 24) - Real.cos t :=
    nonneg_on_Ici_of_deriv (f' := fun u ↦ Real.sin u - (u - u ^ 3 / 6))
      (fun u ↦ ((((hasDerivAt_const u 1).sub ((hasDerivAt_pow 2 u).div_const 2)).add
        ((hasDerivAt_pow 4 u).div_const 24)).sub (Real.hasDerivAt_cos u)).congr_deriv (by ring))
      (by norm_num) h1
  have h3 : ∀ t ≥ 0, 0 ≤ (t - t ^ 3 / 6 + t ^ 5 / 120) - Real.sin t :=
    nonneg_on_Ici_of_deriv (f' := fun u ↦ (1 - u ^ 2 / 2 + u ^ 4 / 24) - Real.cos u)
      (fun u ↦ ((((hasDerivAt_id u).sub ((hasDerivAt_pow 3 u).div_const 6)).add
        ((hasDerivAt_pow 5 u).div_const 120)).sub (Real.hasDerivAt_sin u)).congr_deriv (by ring))
      (by norm_num) h2
  exact ⟨by linarith [h1 y hy], by linarith [h2 y hy], by linarith [h3 y hy]⟩

private lemma tendsto_sin_div_nhdsGT_zero :
    Tendsto (fun y : ℝ ↦ Real.sin y / y) (𝓝[>] 0) (𝓝 1) := by
  simpa using tendsto_slope_nhdsGT (Real.hasDerivAt_sin 0)

private lemma tendsto_cos_sub_quad_div_sq :
    Tendsto (fun y : ℝ ↦ (Real.cos y - (1 - y ^ 2 / 2)) / y ^ 2) (𝓝[>] 0) (𝓝 0) := by
  refine squeeze_zero' ?_ ?_ (by
    simpa using (((continuous_pow 2 : Continuous fun y : ℝ ↦ y ^ 2).tendsto 0).mono_left
      nhdsWithin_le_nhds).div_const (24 : ℝ))
  · filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
    exact div_nonneg (by linarith [Real.one_sub_sq_div_two_le_cos (x := y)]) (by positivity)
  · filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
    rw [div_le_iff₀ (sq_pos_of_pos hy)]; linarith [(sin_cos_taylor_bounds hy.le).2.1]

private lemma tendsto_sin_sub_cubic_div_cube :
    Tendsto (fun y : ℝ ↦ (Real.sin y - (y - y ^ 3 / 6)) / y ^ 3) (𝓝[>] 0) (𝓝 0) := by
  refine squeeze_zero' ?_ ?_ (by
    simpa using (((continuous_pow 2 : Continuous fun y : ℝ ↦ y ^ 2).tendsto 0).mono_left
      nhdsWithin_le_nhds).div_const (120 : ℝ))
  · filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
    exact div_nonneg (by linarith [(sin_cos_taylor_bounds hy.le).1]) (by positivity)
  · filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
    rw [div_le_iff₀ (pow_pos hy 3)]; linarith [(sin_cos_taylor_bounds hy.le).2.2]

private lemma tendsto_sqrtF_and_kappa_of_exp {A c : ℝ} (hA : 0 < A) {F F' : ℝ → ℝ}
    (hFpos : ∀ᶠ t in 𝓝[>] 0, 0 < F t)
    (hp : Tendsto (fun t ↦ (t ^ 2 * F t - A) / t ^ 2) (𝓝[>] 0) (𝓝 c))
    (hq : Tendsto (fun t ↦ (t ^ 3 * (-F' t) - 2 * A) / t ^ 2) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun t ↦ (t * Real.sqrt (F t) - Real.sqrt A) / t ^ 2) (𝓝[>] 0)
      (𝓝 (c / (2 * Real.sqrt A))) ∧
    Tendsto (fun t ↦ (2 / Real.sqrt A - (-F' t / (F t * Real.sqrt (F t)))) / t ^ 2) (𝓝[>] 0)
      (𝓝 (3 * c / (A * Real.sqrt A))) := by
  have hsA : 0 < Real.sqrt A := sqrt_pos.mpr hA
  have hsqA : Real.sqrt A ^ 2 = A := sq_sqrt hA.le
  have ht2 : Tendsto (fun t : ℝ ↦ t ^ 2) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((continuous_pow 2 : Continuous fun t : ℝ ↦ t ^ 2).tendsto 0).mono_left
      nhdsWithin_le_nhds
  have hp_val : Tendsto (fun t ↦ t ^ 2 * F t) (𝓝[>] 0) (𝓝 A) := by
    have h0 := (hp.mul ht2).add_const A; rw [mul_zero, zero_add] at h0
    refine h0.congr' (eventually_nhdsWithin_of_forall fun t (ht : 0 < t) ↦ by
      field_simp [ht.ne']; ring)
  have hsqrtF : Tendsto (fun t ↦ (t * Real.sqrt (F t) - Real.sqrt A) / t ^ 2) (𝓝[>] 0)
      (𝓝 (c / (2 * Real.sqrt A))) := by
    have hlim := hp.div (hp_val.sqrt.add_const (Real.sqrt A)) (by positivity)
    rw [show Real.sqrt A + Real.sqrt A = 2 * Real.sqrt A by ring] at hlim
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin, hFpos] with t (ht : 0 < t) hFt
    have hpos2 : 0 < t ^ 2 * F t := mul_pos (sq_pos_of_pos ht) hFt
    have htF : t * Real.sqrt (F t) = Real.sqrt (t ^ 2 * F t) := by
      rw [Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht.le]
    dsimp only [Pi.div_apply]; rw [htF]
    field_simp [ht.ne', (show Real.sqrt (t ^ 2 * F t) + Real.sqrt A ≠ 0 by positivity)]
    linarith [show (Real.sqrt (t ^ 2 * F t) - Real.sqrt A) *
      (Real.sqrt (t ^ 2 * F t) + Real.sqrt A) = t ^ 2 * F t - A by
      rw [mul_comm, ← sq_sub_sq, sq_sqrt hpos2.le, hsqA]]
  have hinv : Tendsto (fun t ↦ (1 / (A * Real.sqrt A) -
      1 / ((t ^ 2 * F t) * Real.sqrt (t ^ 2 * F t))) / t ^ 2) (𝓝[>] 0)
      (𝓝 (3 * c / (2 * A ^ 2 * Real.sqrt A))) := by
    have htop := ((hp_val.sqrt.pow 2).add (hp_val.sqrt.mul_const (Real.sqrt A))).add_const A
    rw [hsqA, Real.mul_self_sqrt hA.le, show A + A + A = 3 * A by ring] at htop
    have hprod := hsqrtF.mul
      (htop.div ((hp_val.mul hp_val.sqrt).const_mul (A * Real.sqrt A)) (by positivity))
    rw [show c / (2 * Real.sqrt A) * (3 * A / (A * Real.sqrt A * (A * Real.sqrt A))) =
        3 * c / (2 * A ^ 2 * Real.sqrt A) by field_simp [hA.ne', hsA.ne']; rw [hsqA]] at hprod
    refine hprod.congr' ?_
    filter_upwards [self_mem_nhdsWithin, hFpos] with t (ht : 0 < t) hFt
    have hpos2 : 0 < t ^ 2 * F t := mul_pos (sq_pos_of_pos ht) hFt
    have hsq2 : Real.sqrt (t ^ 2 * F t) ^ 2 = t ^ 2 * F t := sq_sqrt hpos2.le
    have htF : t * Real.sqrt (F t) = Real.sqrt (t ^ 2 * F t) := by
      rw [Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht.le]
    dsimp only [Pi.div_apply]; rw [htF]
    field_simp [ht.ne', hA.ne', hsA.ne', hpos2.ne', (sqrt_pos.mpr hpos2).ne']
    set u : ℝ := Real.sqrt (t ^ 2 * F t); set v : ℝ := Real.sqrt A
    rw [← hsq2, ← hsqA]; ring
  have hκ : Tendsto (fun t ↦ (2 / Real.sqrt A - (-F' t / (F t * Real.sqrt (F t)))) / t ^ 2)
      (𝓝[>] 0) (𝓝 (3 * c / (A * Real.sqrt A))) := by
    have hcomb := (hinv.const_mul (2 * A)).sub (hq.div (hp_val.mul hp_val.sqrt) (by positivity))
    rw [show 2 * A * (3 * c / (2 * A ^ 2 * Real.sqrt A)) - 0 / (A * Real.sqrt A) =
        3 * c / (A * Real.sqrt A) by rw [zero_div, sub_zero]; field_simp [hA.ne', hsA.ne']] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [self_mem_nhdsWithin, hFpos] with t (ht : 0 < t) hFt
    dsimp only [Pi.div_apply]
    rw [show Real.sqrt (t ^ 2 * F t) = t * Real.sqrt (F t) by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq ht.le]]
    field_simp [ht.ne', hA.ne', hsA.ne', hFt.ne', (sqrt_pos.mpr hFt).ne']; ring
  exact ⟨hsqrtF, hκ⟩

lemma prufer_small_arg_package {α c C₀ : ℝ} (hα₁ : -1 / 2 < α) (hα₂ : α < 1 / 2)
    (hC₀ : 0 < C₀) {y y' F : ℝ → ℝ}
    (hy_lim : Tendsto (fun t ↦ t ^ (-(α + 1 / 2)) * y t) (𝓝[>] 0) (𝓝 C₀))
    (hlog_lim : Tendsto (fun t ↦ (t * (y' t / y t) - (α + 1 / 2)) / t ^ 2) (𝓝[>] 0)
      (𝓝 (-c / (2 * (α + 1)))))
    (hF_lim : Tendsto (fun t ↦ (t * Real.sqrt (F t) - Real.sqrt (1 / 4 - α ^ 2)) / t ^ 2) (𝓝[>] 0)
      (𝓝 (c / (2 * Real.sqrt (1 / 4 - α ^ 2))))) :
    let A : ℝ := 1 / 4 - α ^ 2
    let φ₀ : ℝ := Real.arctan (Real.sqrt A / (α + 1 / 2))
    (∀ᶠ t in 𝓝[>] 0, 0 < y t ∧ 0 < y' t ∧ 0 < Real.sqrt (F t)) ∧
    Tendsto (fun t ↦ (Real.arctan (Real.sqrt (F t) * y t / y' t) - φ₀) / t ^ 2) (𝓝[>] 0)
      (𝓝 (3 * c / (4 * Real.sqrt A * (α + 1)))) ∧
    Tendsto (fun t ↦ t ^ (-(α + 1 / 2)) * Real.sqrt (y t ^ 2 + y' t ^ 2 / F t)) (𝓝[>] 0)
      (𝓝 (C₀ * Real.sqrt (1 + (α + 1 / 2) ^ 2 / A))) := by
  intro A φ₀
  set p : ℝ := α + 1 / 2
  set z₀ : ℝ := Real.sqrt A / p
  have hp_pos : 0 < p := by dsimp only [p]; linarith
  have hA : 0 < A := by dsimp only [A]; nlinarith
  have hAp : A = p * (1 - p) := by dsimp only [A, p]; ring
  have hsA : 0 < Real.sqrt A := sqrt_pos.mpr hA
  have hsqA : Real.sqrt A ^ 2 = A := sq_sqrt hA.le
  have hα1 : 0 < α + 1 := by linarith
  have hα1_eq : α + 1 = p + 1 / 2 := by dsimp only [p]; ring
  have ht2 : Tendsto (fun t : ℝ ↦ t ^ 2) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((continuous_pow 2 : Continuous fun t : ℝ ↦ t ^ 2).tendsto 0).mono_left
      nhdsWithin_le_nhds
  have hq_lim : Tendsto (fun t ↦ t * (y' t / y t)) (𝓝[>] 0) (𝓝 p) := by
    have h0 := (hlog_lim.mul ht2).add_const p; rw [mul_zero, zero_add] at h0
    refine h0.congr' (eventually_nhdsWithin_of_forall fun t (ht : 0 < t) ↦ by
      field_simp [ht.ne']; ring)
  have hp_lim : Tendsto (fun t ↦ t * Real.sqrt (F t)) (𝓝[>] 0) (𝓝 (Real.sqrt A)) := by
    have h0 := (hF_lim.mul ht2).add_const (Real.sqrt A); rw [mul_zero, zero_add] at h0
    refine h0.congr' (eventually_nhdsWithin_of_forall fun t (ht : 0 < t) ↦ by
      change (t * Real.sqrt (F t) - Real.sqrt A) / t ^ 2 * t ^ 2 + Real.sqrt A = _
      field_simp [ht.ne']; ring)
  have hev_pos : ∀ᶠ t in 𝓝[>] 0, 0 < y t ∧ 0 < y' t ∧ 0 < Real.sqrt (F t) := by
    filter_upwards [self_mem_nhdsWithin, hy_lim.eventually (Ioi_mem_nhds hC₀),
      hq_lim.eventually (Ioi_mem_nhds hp_pos), hp_lim.eventually (Ioi_mem_nhds hsA)]
      with t ht hy hq hp
    have hypos : 0 < y t := pos_of_mul_pos_right hy (rpow_pos_of_pos ht _).le
    exact ⟨hypos, (div_pos_iff_of_pos_right hypos).mp (pos_of_mul_pos_right hq ht.le),
      pos_of_mul_pos_right hp ht.le⟩
  let z : ℝ → ℝ := fun t ↦ Real.sqrt (F t) * y t / y' t
  have hz_deriv_lim : Tendsto (fun t ↦ (z t - z₀) / t ^ 2) (𝓝[>] 0)
      (𝓝 (z₀ * (3 * c / (4 * A * (α + 1))))) := by
    have hq := ((hF_lim.const_mul p).sub (hlog_lim.const_mul (Real.sqrt A))).div
      (hq_lim.mul_const p) (by positivity)
    have hval : (p * (c / (2 * Real.sqrt A)) - Real.sqrt A * (-c / (2 * (α + 1)))) / (p * p) =
        z₀ * (3 * c / (4 * A * (α + 1))) := by
      dsimp only [z₀]
      field_simp [hA.ne', hsA.ne', hp_pos.ne', hα1.ne']; rw [hsqA, hAp, hα1_eq]; ring
    rw [hval] at hq
    refine hq.congr' ?_
    filter_upwards [self_mem_nhdsWithin, hev_pos] with t (ht : 0 < t) ⟨hypos, hyppos, _⟩
    change (p * ((t * Real.sqrt (F t) - Real.sqrt A) / t ^ 2) -
      Real.sqrt A * ((t * (y' t / y t) - p) / t ^ 2)) / (t * (y' t / y t) * p) =
      (Real.sqrt (F t) * y t / y' t - Real.sqrt A / p) / t ^ 2
    field_simp [ht.ne', hypos.ne', hyppos.ne', hp_pos.ne']; ring
  have hz_lim : Tendsto z (𝓝[>] 0) (𝓝 z₀) := by
    have h0 := (hz_deriv_lim.mul ht2).add_const z₀; rw [mul_zero, zero_add] at h0
    refine h0.congr' (eventually_nhdsWithin_of_forall fun t (ht : 0 < t) ↦ by
      field_simp [ht.ne']; ring)
  have h1z₀ : 1 + z₀ ^ 2 = 1 / p := by
    dsimp only [z₀]; field_simp [hp_pos.ne']; rw [hsqA, hAp]; ring
  have hφ_lim : Tendsto (fun t ↦ (Real.arctan (z t) - φ₀) / t ^ 2) (𝓝[>] 0)
      (𝓝 (3 * c / (4 * Real.sqrt A * (α + 1)))) := by
    let sl : ℝ → ℝ := fun u ↦ if u = z₀ then (1 + z₀ ^ 2)⁻¹ else (Real.arctan u - φ₀) / (u - z₀)
    have hsl : Tendsto sl (𝓝 z₀) (𝓝 (1 + z₀ ^ 2)⁻¹) := by
      rw [Metric.tendsto_nhds]; intro ε hε
      have hne := Metric.tendsto_nhds.mp
        (hasDerivAt_iff_tendsto_slope.mp (Real.hasDerivAt_arctan z₀)) ε hε
      rw [eventually_nhdsWithin_iff] at hne
      filter_upwards [hne] with u hu
      by_cases huz : u = z₀
      · simp [sl, huz, hε]
      · simp only [sl, huz, ↓reduceIte]; simpa [slope_def_field, φ₀, z₀, p] using hu huz
    have hcomp := (hsl.comp hz_lim).mul hz_deriv_lim
    have hval : (1 + z₀ ^ 2)⁻¹ * (z₀ * (3 * c / (4 * A * (α + 1)))) =
        3 * c / (4 * Real.sqrt A * (α + 1)) := by
      rw [h1z₀, one_div, inv_inv]; dsimp only [z₀]
      field_simp [hA.ne', hsA.ne', hp_pos.ne', hα1.ne']; rw [hsqA]; ring
    rw [hval] at hcomp
    refine hcomp.congr' (eventually_nhdsWithin_of_forall fun t (ht : 0 < t) ↦ ?_)
    dsimp only [Function.comp_apply, sl]
    by_cases hzt : z t = z₀
    · simp [hzt, φ₀, z₀, p]
    · simp only [hzt, ↓reduceIte]; field_simp [sub_ne_zero.mpr hzt, ht.ne']
  have hR_lim : Tendsto (fun t ↦ t ^ (-(α + 1 / 2)) * Real.sqrt (y t ^ 2 + y' t ^ 2 / F t))
      (𝓝[>] 0) (𝓝 (C₀ * Real.sqrt (1 + (α + 1 / 2) ^ 2 / A))) := by
    have hrad : Tendsto (fun t ↦ Real.sqrt (1 + (t * (y' t / y t)) ^ 2 / (t * Real.sqrt (F t)) ^ 2))
        (𝓝[>] 0) (𝓝 (Real.sqrt (1 + p ^ 2 / A))) := by
      have h1 := ((hq_lim.pow 2).div (hp_lim.pow 2) (by rw [hsqA]; exact hA.ne')).const_add 1
      rw [hsqA] at h1; exact h1.sqrt
    refine (hy_lim.mul hrad).congr' ?_
    filter_upwards [self_mem_nhdsWithin, hev_pos] with t (ht : 0 < t) ⟨hypos, _, hsFpos⟩
    have hFpos : 0 < F t := by
      by_contra hle; push Not at hle; rw [Real.sqrt_eq_zero_of_nonpos hle] at hsFpos
      exact lt_irrefl 0 hsFpos
    rw [mul_assoc]; congr 1
    rw [← Real.sqrt_sq hypos.le, ← Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hypos.le]
    congr 1; rw [mul_pow, mul_pow, sq_sqrt hFpos.le]; field_simp [ht.ne', hypos.ne', hFpos.ne']
  exact ⟨hev_pos, hφ_lim, hR_lim⟩

lemma besV_small_arg_limits {α c N : ℝ} (hα₁ : -1 / 2 < α) (hα₂ : α < 1 / 2)
    (hc : 0 < c) (hN : 0 < N) :
    let A : ℝ := 1 / 4 - α ^ 2
    let C₀ : ℝ := c * N ^ α / (2 ^ α * Real.Gamma (α + 1))
    Tendsto (fun s ↦ s ^ (-(α + 1 / 2)) * besV α c N s) (𝓝[>] 0) (𝓝 C₀) ∧
    Tendsto (fun s ↦ (s * (besVDeriv α c N s / besV α c N s) - (α + 1 / 2)) / s ^ 2) (𝓝[>] 0)
      (𝓝 (-N ^ 2 / (2 * (α + 1)))) ∧
    Tendsto (fun s ↦ (s * Real.sqrt (besPsi N A s) - Real.sqrt A) / s ^ 2) (𝓝[>] 0)
      (𝓝 (N ^ 2 / (2 * Real.sqrt A))) ∧
    Tendsto (fun s ↦ (2 / Real.sqrt A - (-besPsiDeriv A s /
        (besPsi N A s * Real.sqrt (besPsi N A s)))) / s ^ 2) (𝓝[>] 0)
      (𝓝 (3 * N ^ 2 / (A * Real.sqrt A))) := by
  intro A C₀
  have hA : 0 < A := by dsimp only [A]; nlinarith
  have hα1 : 0 < α + 1 := by linarith
  have hGα : 0 < Real.Gamma (α + 1) := Real.Gamma_pos_of_pos hα1
  have hscale : Tendsto (fun s : ℝ ↦ N * s) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨by
      have hc0 : Continuous fun s : ℝ ↦ N * s := by fun_prop
      simpa using (hc0.tendsto 0).mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun _ hs ↦ mul_pos hN hs⟩
  have hJ0 := (Real.tendsto_rpow_neg_mul_besselJ_nhdsGT_zero α).comp hscale
  have hJ1 := (Real.tendsto_rpow_neg_mul_besselJ_nhdsGT_zero (α + 1)).comp hscale
  have h1 : Tendsto (fun s ↦ s ^ (-(α + 1 / 2)) * besV α c N s) (𝓝[>] 0) (𝓝 C₀) := by
    have hm := hJ0.const_mul (c * N ^ α)
    rw [show c * N ^ α * ((2 : ℝ) ^ α * Real.Gamma (α + 1))⁻¹ = C₀ by
      dsimp only [C₀]; rw [div_eq_mul_inv]] at hm
    refine hm.congr' (eventually_nhdsWithin_of_forall fun s (hs : 0 < s) ↦ ?_)
    dsimp only [Function.comp_apply, besV]
    rw [Real.mul_rpow hN.le hs.le, Real.sqrt_eq_rpow]
    have hNpow : N ^ α * N ^ (-α) = 1 := by rw [← Real.rpow_add hN, add_neg_cancel, Real.rpow_zero]
    have hspow : s ^ (-(α + 1 / 2)) * s ^ (1 / 2 : ℝ) = s ^ (-α) := by
      rw [← Real.rpow_add hs]; congr 1; ring
    calc c * N ^ α * (N ^ (-α) * s ^ (-α) * Real.besselJ α (N * s))
        = c * (N ^ α * N ^ (-α)) * s ^ (-α) * Real.besselJ α (N * s) := by ring
      _ = s ^ (-(α + 1 / 2)) * (c * s ^ (1 / 2 : ℝ) * Real.besselJ α (N * s)) := by
          rw [hNpow, mul_one, ← hspow]; ring
  have h2 : Tendsto (fun s ↦ (s * (besVDeriv α c N s / besV α c N s) - (α + 1 / 2)) / s ^ 2)
      (𝓝[>] 0) (𝓝 (-N ^ 2 / (2 * (α + 1)))) := by
    have hrat := (hJ1.div hJ0 (inv_ne_zero (by positivity))).const_mul (-N ^ 2)
    have hval : -N ^ 2 * (((2 : ℝ) ^ (α + 1) * Real.Gamma (α + 1 + 1))⁻¹ /
        ((2 : ℝ) ^ α * Real.Gamma (α + 1))⁻¹) = -N ^ 2 / (2 * (α + 1)) := by
      rw [Real.rpow_add two_pos, Real.rpow_one, Real.Gamma_add_one hα1.ne']
      field_simp [(rpow_pos_of_pos two_pos α).ne', hGα.ne', hα1.ne']
    rw [hval] at hrat
    refine hrat.congr' ?_
    filter_upwards [self_mem_nhdsWithin,
      hJ0.eventually (Ioi_mem_nhds (inv_pos.mpr (by positivity)))] with s (hs : 0 < s) hJpos
    have hJne : Real.besselJ α (N * s) ≠ 0 :=
      (pos_of_mul_pos_right hJpos (rpow_pos_of_pos (mul_pos hN hs) _).le).ne'
    dsimp only [Pi.div_apply, Function.comp_apply, besV, besVDeriv]
    rw [show (N * s) ^ (-(α + 1)) = (N * s) ^ (-α) * (N * s)⁻¹ by
      rw [show -(α + 1) = -α + (-1 : ℝ) by ring, Real.rpow_add (mul_pos hN hs), Real.rpow_neg_one]]
    field_simp [hc.ne', (sqrt_pos.mpr hs).ne', hN.ne', hs.ne', hJne,
      (rpow_pos_of_pos (mul_pos hN hs) (-α)).ne']; ring
  obtain ⟨h3, h4⟩ := tendsto_sqrtF_and_kappa_of_exp (c := N ^ 2) hA
    (F := besPsi N A) (F' := besPsiDeriv A)
    (eventually_nhdsWithin_of_forall fun _ hs ↦ besPsi_pos hA hs)
    (tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun s (hs : 0 < s) ↦ by
      dsimp only [besPsi]; field_simp [hs.ne']; ring))
    (tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun s (hs : 0 < s) ↦ by
      dsimp only [besPsiDeriv]; field_simp [hs.ne']; ring))
  exact ⟨h1, h2, h3, h4⟩

lemma jacobiPoly_eval_one_gamma_and_deriv {α β : ℝ} (hα : -1 < α) (n : ℕ) :
    (jacobiPoly ℝ α β n).eval 1 = Real.Gamma ((n : ℝ) + α + 1) / (Real.Gamma (α + 1) * (n ! : ℝ)) ∧
    0 < (jacobiPoly ℝ α β n).eval 1 ∧
    (jacobiPoly ℝ α β n).derivative.eval 1 / (jacobiPoly ℝ α β n).eval 1 =
      (n : ℝ) * ((n : ℝ) + α + β + 1) / (2 * (α + 1)) := by
  have hα1 : 0 < α + 1 := by linarith
  have hev1 : (jacobiPoly ℝ α β n).eval 1 =
      Real.Gamma ((n : ℝ) + α + 1) / (Real.Gamma (α + 1) * (n ! : ℝ)) := by
    rw [eval_one_jacobiPoly]
    have hpoch : (n ! : ℝ) * Ring.choose (α + n) n = (ascPochhammer ℝ n).eval (α + 1) := by
      have h1 : (n ! : ℝ) * Ring.multichoose (α + 1) n = (ascPochhammer ℕ n).smeval (α + 1) := by
        simpa [nsmul_eq_mul] using Ring.factorial_nsmul_multichoose_eq_ascPochhammer (α + 1) n
      rw [Ring.multichoose_eq, ascPochhammer_smeval_eq_eval] at h1
      simpa [show α + 1 + n - 1 = α + n by ring] using h1
    have hG := Real.Gamma_add_nat_div_Gamma_eq (α + 1)
      (fun k ↦ by linarith [k.cast_nonneg (α := ℝ)]) (n := n)
    rw [← hpoch, show α + 1 + (n : ℝ) = (n : ℝ) + α + 1 by ring] at hG
    have hnfac : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    have hGα : Real.Gamma (α + 1) ≠ 0 := (Real.Gamma_pos_of_pos hα1).ne'
    field_simp [hnfac, hGα] at hG ⊢; linear_combination -hG
  have hpos1 : 0 < (jacobiPoly ℝ α β n).eval 1 := by
    rw [hev1]
    exact div_pos (Real.Gamma_pos_of_pos (by linarith [n.cast_nonneg (α := ℝ)]))
      (mul_pos (Real.Gamma_pos_of_pos hα1) (Nat.cast_pos.mpr n.factorial_pos))
  have hderiv1 : (jacobiPoly ℝ α β n).derivative.eval 1 / (jacobiPoly ℝ α β n).eval 1 =
      (n : ℝ) * ((n : ℝ) + α + β + 1) / (2 * (α + 1)) := by
    have hode := congrArg (Polynomial.eval (1 : ℝ)) (jacobiPoly_ode ℝ α β n)
    simp only [eval_add, eval_mul, eval_sub, eval_one, eval_pow, eval_X, eval_C, eval_zero] at hode
    field_simp [hpos1.ne', hα1.ne']; linarith
  exact ⟨hev1, hpos1, hderiv1⟩

lemma jacU_small_arg_limits {α β : ℝ} (hα₁ : -1 / 2 < α) (hα₂ : α < 1 / 2)
    (hβ₁ : -1 / 2 < β) (hβ₂ : β < 1 / 2) (n : ℕ) :
    let N : ℝ := (n : ℝ) + (α + β + 1) / 2
    let A : ℝ := 1 / 4 - α ^ 2
    let B : ℝ := 1 / 4 - β ^ 2
    let M : ℝ := N ^ 2 + A / 12 + B / 4
    let C₀ : ℝ := (2 : ℝ) ^ (-(α + 1 / 2)) *
      (Real.Gamma ((n : ℝ) + α + 1) / (Real.Gamma (α + 1) * (n ! : ℝ)))
    Tendsto (fun t ↦ t ^ (-(α + 1 / 2)) * jacU α β n t) (𝓝[>] 0) (𝓝 C₀) ∧
    Tendsto (fun t ↦ (t * (jacUDeriv α β n t / jacU α β n t) - (α + 1 / 2)) / t ^ 2) (𝓝[>] 0)
      (𝓝 (-M / (2 * (α + 1)))) ∧
    Tendsto (fun t ↦ (t * Real.sqrt (jacPhi N A B t) - Real.sqrt A) / t ^ 2) (𝓝[>] 0)
      (𝓝 (M / (2 * Real.sqrt A))) ∧
    Tendsto (fun t ↦ (2 / Real.sqrt A - (-jacPhiDeriv A B t /
        (jacPhi N A B t * Real.sqrt (jacPhi N A B t)))) / t ^ 2) (𝓝[>] 0)
      (𝓝 (3 * M / (A * Real.sqrt A))) := by
  intro N A B M C₀
  have hA : 0 < A := by dsimp only [A]; nlinarith
  have hB : 0 < B := by dsimp only [B]; nlinarith
  have hα1 : 0 < α + 1 := by linarith
  have hhalf : Tendsto (fun t : ℝ ↦ t / 2) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨by
      have hc0 : Continuous fun t : ℝ ↦ t / 2 := by fun_prop
      simpa using (hc0.tendsto 0).mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun _ ht ↦ half_pos ht⟩
  have hsin_h : Tendsto (fun t : ℝ ↦ Real.sin (t / 2) / (t / 2)) (𝓝[>] 0) (𝓝 1) :=
    tendsto_sin_div_nhdsGT_zero.comp hhalf
  have hcos_h : Tendsto (fun t : ℝ ↦ Real.cos (t / 2)) (𝓝[>] 0) (𝓝 1) := by
    have hc : Continuous fun t : ℝ ↦ Real.cos (t / 2) := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  obtain ⟨hP1_eq, hP1_pos, hP1_deriv⟩ :=
    jacobiPoly_eval_one_gamma_and_deriv (α := α) (β := β) (by linarith) n
  have hP_lim : Tendsto (fun t : ℝ ↦ (jacobiPoly ℝ α β n).eval (Real.cos t)) (𝓝[>] 0)
      (𝓝 ((jacobiPoly ℝ α β n).eval 1)) := by
    have hc : Continuous fun t : ℝ ↦ (jacobiPoly ℝ α β n).eval (Real.cos t) :=
      (jacobiPoly ℝ α β n).continuous.comp Real.continuous_cos
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have h1 : Tendsto (fun t ↦ t ^ (-(α + 1 / 2)) * jacU α β n t) (𝓝[>] 0) (𝓝 C₀) := by
    have hpow1 : Tendsto (fun t : ℝ ↦ (Real.sin (t / 2) / t) ^ (α + 1 / 2)) (𝓝[>] 0)
        (𝓝 ((1 / 2 : ℝ) ^ (α + 1 / 2))) :=
      ((hsin_h.div_const 2).congr fun t ↦ by ring).rpow_const (Or.inl (by norm_num))
    have hpow2 : Tendsto (fun t : ℝ ↦ Real.cos (t / 2) ^ (β + 1 / 2)) (𝓝[>] 0) (𝓝 1) := by
      simpa using hcos_h.rpow_const (p := β + 1 / 2) (Or.inl one_ne_zero)
    have hprod := (hpow1.mul hpow2).mul hP_lim
    rw [show (1 / 2 : ℝ) ^ (α + 1 / 2) * 1 * (jacobiPoly ℝ α β n).eval 1 = C₀ by
      dsimp only [C₀]; rw [mul_one, hP1_eq, one_div, Real.inv_rpow zero_le_two,
        ← Real.rpow_neg zero_le_two]] at hprod
    refine hprod.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with t ht
    dsimp only [jacU]
    rw [Real.div_rpow (sin_half_pos_of_mem_Ioo ht).le ht.1.le, div_eq_mul_inv,
      ← Real.rpow_neg ht.1.le]; ring
  have h2 : Tendsto (fun t ↦ (t * (jacUDeriv α β n t / jacU α β n t) - (α + 1 / 2)) / t ^ 2)
      (𝓝[>] 0) (𝓝 (-M / (2 * (α + 1)))) := by
    have hcot_lim : Tendsto (fun t : ℝ ↦ (t / 2 * Real.cos (t / 2) / Real.sin (t / 2) - 1) / t ^ 2)
        (𝓝[>] 0) (𝓝 (-(1 / 12 : ℝ))) := by
      have hy : Tendsto (fun y : ℝ ↦ (y * Real.cos y - Real.sin y) / y ^ 3) (𝓝[>] 0)
          (𝓝 (-(1 / 3 : ℝ))) := by
        have hcomb := (tendsto_cos_sub_quad_div_sq.sub tendsto_sin_sub_cubic_div_cube).sub_const
          (1 / 3 : ℝ)
        rw [sub_self, zero_sub] at hcomb
        refine hcomb.congr' (eventually_nhdsWithin_of_forall fun y (hy : 0 < y) ↦ by
          field_simp [hy.ne']; ring)
      have hdiv := ((hy.comp hhalf).div hsin_h one_ne_zero).div_const 4
      rw [div_one, show -(1 / 3 : ℝ) / 4 = -(1 / 12 : ℝ) by norm_num] at hdiv
      refine hdiv.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with t ht
      change ((t / 2 * Real.cos (t / 2) - Real.sin (t / 2)) / (t / 2) ^ 3 /
        (Real.sin (t / 2) / (t / 2))) / 4 = _
      field_simp [ht.1.ne', (sin_half_pos_of_mem_Ioo ht).ne']; ring
    have htan_lim : Tendsto (fun t : ℝ ↦ (t * (Real.sin (t / 2) / Real.cos (t / 2))) / t ^ 2)
        (𝓝[>] 0) (𝓝 (1 / 2 : ℝ)) := by
      have hdiv := (hsin_h.div hcos_h one_ne_zero).div_const 2
      rw [div_one] at hdiv
      refine hdiv.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with t ht
      change (Real.sin (t / 2) / (t / 2) / Real.cos (t / 2)) / 2 = _
      field_simp [ht.1.ne', (cos_half_pos_of_mem_Ioo ht).ne']
    have hPd_lim : Tendsto (fun t : ℝ ↦ t * Real.sin t *
        ((jacobiPoly ℝ α β n).derivative.eval (Real.cos t) /
          (jacobiPoly ℝ α β n).eval (Real.cos t)) / t ^ 2)
        (𝓝[>] 0) (𝓝 ((n : ℝ) * ((n : ℝ) + α + β + 1) / (2 * (α + 1)))) := by
      have hP' : Tendsto (fun t : ℝ ↦ (jacobiPoly ℝ α β n).derivative.eval (Real.cos t))
          (𝓝[>] 0) (𝓝 ((jacobiPoly ℝ α β n).derivative.eval 1)) := by
        have hc : Continuous fun t : ℝ ↦ (jacobiPoly ℝ α β n).derivative.eval (Real.cos t) :=
          (jacobiPoly ℝ α β n).derivative.continuous.comp Real.continuous_cos
        simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
      have hprod := tendsto_sin_div_nhdsGT_zero.mul (hP'.div hP_lim hP1_pos.ne')
      rw [one_mul, hP1_deriv] at hprod
      refine hprod.congr' (eventually_nhdsWithin_of_forall fun t (ht : 0 < t) ↦ ?_)
      dsimp only [Pi.div_apply]; field_simp [ht.ne']
    have htot := ((hcot_lim.const_mul (α + 1 / 2)).sub (htan_lim.const_mul ((β + 1 / 2) / 2))).sub
      hPd_lim
    rw [show (α + 1 / 2) * -(1 / 12 : ℝ) - (β + 1 / 2) / 2 * (1 / 2 : ℝ) -
        (n : ℝ) * ((n : ℝ) + α + β + 1) / (2 * (α + 1)) = -M / (2 * (α + 1)) by
      dsimp only [M, N, A, B]; field_simp [hα1.ne']; ring] at htot
    refine htot.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT Real.pi_pos,
      hP_lim.eventually (Ioi_mem_nhds hP1_pos)] with t ht hPt
    have hs := sin_half_pos_of_mem_Ioo ht; have hc := cos_half_pos_of_mem_Ioo ht
    dsimp only [jacU, jacUDeriv]
    have hw_ne : Real.sin (t / 2) ^ (α + 1 / 2) * Real.cos (t / 2) ^ (β + 1 / 2) ≠ 0 :=
      mul_ne_zero (rpow_pos_of_pos hs _).ne' (rpow_pos_of_pos hc _).ne'
    field_simp [ht.1.ne', hs.ne', hc.ne', hw_ne, hPt.ne']; ring
  have hΦt2 : Tendsto (fun t : ℝ ↦ (t ^ 2 * jacPhi N A B t - A) / t ^ 2) (𝓝[>] 0) (𝓝 M) := by
    have hsin_sq_lim : Tendsto (fun t : ℝ ↦ (t ^ 2 / (4 * Real.sin (t / 2) ^ 2) - 1) / t ^ 2)
        (𝓝[>] 0) (𝓝 (1 / 12 : ℝ)) := by
      have hy : Tendsto (fun y : ℝ ↦ (y - Real.sin y) / y ^ 3) (𝓝[>] 0) (𝓝 (1 / 6 : ℝ)) := by
        have h0 := (tendsto_sin_sub_cubic_div_cube.neg).add_const (1 / 6 : ℝ)
        rw [neg_zero, zero_add] at h0
        refine h0.congr' (eventually_nhdsWithin_of_forall fun y (hy : 0 < y) ↦ by
          field_simp [hy.ne']; ring)
      have hplus : Tendsto (fun y : ℝ ↦ (y + Real.sin y) / y) (𝓝[>] 0) (𝓝 2) := by
        simpa [one_add_one_eq_two] using ((tendsto_const_nhds (x := (1 : ℝ))).add
          tendsto_sin_div_nhdsGT_zero).congr'
            (eventually_nhdsWithin_of_forall fun y (hy : 0 < y) ↦ by field_simp [hy.ne'])
      have hcomb := (((hy.mul hplus).div (tendsto_sin_div_nhdsGT_zero.pow 2) (by norm_num)).comp
        hhalf).div_const 4
      rw [show (1 / 6 : ℝ) * 2 / 1 ^ 2 / 4 = 1 / 12 by norm_num] at hcomb
      refine hcomb.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with t ht
      change (((t / 2 - Real.sin (t / 2)) / (t / 2) ^ 3 * ((t / 2 + Real.sin (t / 2)) / (t / 2))) /
        (Real.sin (t / 2) / (t / 2)) ^ 2) / 4 = _
      field_simp [ht.1.ne', (sin_half_pos_of_mem_Ioo ht).ne']; ring
    have hcos_sq_lim : Tendsto (fun t : ℝ ↦ B / (4 * Real.cos (t / 2) ^ 2)) (𝓝[>] 0)
        (𝓝 (B / 4)) := by
      have h0 := (tendsto_const_nhds (x := B)).div ((hcos_h.pow 2).const_mul 4) (by norm_num)
      rwa [one_pow, mul_one] at h0
    have htot := ((tendsto_const_nhds (x := N ^ 2)).add (hsin_sq_lim.const_mul A)).add hcos_sq_lim
    rw [show N ^ 2 + A * (1 / 12 : ℝ) + B / 4 = M by dsimp only [M]; ring] at htot
    refine htot.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with t ht
    dsimp only [jacPhi]
    field_simp [ht.1.ne', (sin_half_pos_of_mem_Ioo ht).ne', (cos_half_pos_of_mem_Ioo ht).ne']; ring
  have hnum_lim : Tendsto (fun t : ℝ ↦ (t ^ 3 * (-jacPhiDeriv A B t) - 2 * A) / t ^ 2)
      (𝓝[>] 0) (𝓝 0) := by
    have htrig0 : Tendsto (fun y : ℝ ↦ (Real.cos y - (Real.sin y / y) ^ 3) / y ^ 2)
        (𝓝[>] 0) (𝓝 0) := by
      have hS := tendsto_sin_div_nhdsGT_zero
      have hS1 : Tendsto (fun y : ℝ ↦ (Real.sin y / y) ^ 2 + Real.sin y / y + 1)
          (𝓝[>] 0) (𝓝 3) := by
        have := ((hS.pow 2).add hS).add_const 1
        rwa [show (1 : ℝ) ^ 2 + 1 + 1 = 3 by norm_num] at this
      have hS2 : Tendsto (fun y : ℝ ↦ (Real.sin y / y) ^ 2 + Real.sin y / y - 2)
          (𝓝[>] 0) (𝓝 0) := by
        have := ((hS.pow 2).add hS).sub_const 2
        rwa [show (1 : ℝ) ^ 2 + 1 - 2 = 0 by norm_num] at this
      have hcomb := (tendsto_cos_sub_quad_div_sq.sub
        (tendsto_sin_sub_cubic_div_cube.mul hS1)).add (hS2.const_mul (1 / 6 : ℝ))
      norm_num at hcomb
      refine hcomb.congr' (eventually_nhdsWithin_of_forall fun y (hy : 0 < y) ↦ by
        field_simp [hy.ne']; ring)
    have hA_term : Tendsto (fun t : ℝ ↦
        2 * A * ((Real.cos (t / 2) - (Real.sin (t / 2) / (t / 2)) ^ 3) / (t / 2) ^ 2) /
          (Real.sin (t / 2) / (t / 2)) ^ 3 / 4) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((((htrig0.comp hhalf).const_mul (2 * A)).div
        (hsin_h.pow 3) (by norm_num)).div_const 4)
    have hB_term : Tendsto (fun t : ℝ ↦ B * t * Real.sin (t / 2) / (4 * Real.cos (t / 2) ^ 3))
        (𝓝[>] 0) (𝓝 0) := by
      have htop : Tendsto (fun t : ℝ ↦ B * t * Real.sin (t / 2)) (𝓝[>] 0) (𝓝 0) := by
        have hc : Continuous fun t : ℝ ↦ B * t * Real.sin (t / 2) := by fun_prop
        simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
      have h0 := htop.div ((hcos_h.pow 3).const_mul 4) (by norm_num)
      rwa [zero_div] at h0
    have hdiff := hA_term.sub hB_term; rw [sub_zero] at hdiff
    refine hdiff.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with t ht
    dsimp only [jacPhiDeriv]
    field_simp [ht.1.ne', (sin_half_pos_of_mem_Ioo ht).ne', (cos_half_pos_of_mem_Ioo ht).ne']; ring
  obtain ⟨h3, h4⟩ := tendsto_sqrtF_and_kappa_of_exp hA
    (F := jacPhi N A B) (F' := jacPhiDeriv A B)
    (Filter.eventually_of_mem (Ioo_mem_nhdsGT Real.pi_pos) fun _ ht ↦ jacPhi_pos hA hB ht)
    hΦt2 hnum_lim
  exact ⟨h1, h2, h3, h4⟩

end SmallArgumentAsymptotics

end Polynomial.JacobiBernstein

end
