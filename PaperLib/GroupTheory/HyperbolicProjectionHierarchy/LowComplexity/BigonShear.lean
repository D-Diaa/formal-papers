module

public import Mathlib.Analysis.Convex.Segment
public import TauCeti.Analysis.Complex.PlaneSeparation.Inside
public import TauCeti.Topology.Homotopy.Isotopy.Basic

import PaperLib.GroupTheory.HyperbolicProjectionHierarchy.LowComplexity.CurveSmoothing
import PaperLib.Topology.JordanCurve.Enclosure
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Complex.Conformal.Jordan.Schoenflies
import TauCeti.Analysis.Normed.Module.Ball.Radial.Cone
import TauCeti.Topology.Homotopy.AmbientIsotopyConj
import TauCeti.Topology.JordanCurve.Path

/-!
# Closed-Form Bigon-Eliminating Vertical Shear Ambient Isotopies

This helper module constructs compactly supported planar ambient isotopies that push an innermost
Jordan bigon (formed by a closed-embedded curve `γ : ℝ → ℂ` and a horizontal or vertical line)
strictly across that line, eliminating the pair of intersection points without introducing new
intersections elsewhere.

1. **Closed-form 1D piecewise-linear shear** (`plShear`): a single branchless expression in `max`,
   `min`, and division whose exact inverse is obtained by swapping its middle parameters, giving
   an elementary ambient isotopy of `ℂ` (`discShearIsotopy`) supported in a vertical collar over
   `[-x₁, x₁]` around the closed unit disc.
2. **Normalized Schoenflies bigon model**: given an upper bigon `B = γ([t₁, t₂]) ∪ [γ t₁, γ t₂]`
   with local strict crossing tails, encloses a slightly lowered Jordan bigon `B'` inside a
   Schoenflies collar of `B` (`filledHull B' ⊆ e₀(closedBall 0 r') ⊆ U`), normalizes a
   Schoenflies homeomorphism `e : ℂ ≃ₜ ℂ` so `e(S_+) = γ([t₁', t₂'])` and `e(S_-) = [γ t₁', γ t₂']`,
   and transports `discShearIsotopy` across `e`.
3. **Four-direction bigon elimination**: proves `exists_ambientIsotopy_eliminate_upper_bigon` and
   deduces the lower, right, and left variants by conjugating with `z ↦ -z`, `z ↦ I * z`, and
   `z ↦ -I * z`.

## Main declarations

- `LowComplexityTorus.exists_ambientIsotopy_eliminate_upper_bigon`
- `LowComplexityTorus.exists_ambientIsotopy_eliminate_lower_bigon`
- `LowComplexityTorus.exists_ambientIsotopy_eliminate_right_bigon`
- `LowComplexityTorus.exists_ambientIsotopy_eliminate_left_bigon`
-/

public section

noncomputable section

open Set Metric Topology Filter Function Complex
open scoped unitInterval

namespace LowComplexityTorus

/-! ### 1. Compactness Thickening Helper -/

private lemma exists_pos_of_isCompact_subset_isOpen {K W : Set ℂ}
    (hK : IsCompact K) (hW : IsOpen W) (hKW : K ⊆ W) :
    ∃ ε > 0, ∀ z : ℂ, (∃ u ∈ K, dist z u ≤ ε) → z ∈ W := by
  by_cases hKe : K = ∅
  · refine ⟨1, one_pos, ?_⟩
    rintro z ⟨u, hu, -⟩
    rw [hKe] at hu
    exact False.elim hu
  · have hrad : ∀ u : ℂ, ∃ r : ℝ, 0 < r ∧ (u ∈ K → ball u (2 * r) ⊆ W) := by
      intro u
      by_cases hu : u ∈ K
      · obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hW u (hKW hu)
        refine ⟨r / 2, half_pos hr, fun _ => ?_⟩
        simpa [mul_div_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)] using hsub
      · exact ⟨1, one_pos, fun h => False.elim (hu h)⟩
    choose r hr_pos hr_sub using hrad
    have hcov : K ⊆ ⋃ u ∈ K, ball u (r u) := fun u hu =>
      mem_iUnion₂.mpr ⟨u, hu, mem_ball_self (hr_pos u)⟩
    obtain ⟨s, hsK, hs_fin, hscov⟩ :=
      hK.elim_finite_subcover_image (fun u _ => isOpen_ball) hcov
    let sf : Finset ℂ := hs_fin.toFinset
    have hsf_ne : sf.Nonempty := by
      obtain ⟨u, hu⟩ := nonempty_iff_ne_empty.mpr hKe
      obtain ⟨v, hv, -⟩ := mem_iUnion₂.mp (hscov hu)
      exact ⟨v, hs_fin.mem_toFinset.mpr hv⟩
    let m : ℝ := sf.inf' hsf_ne r
    have hm_pos : 0 < m := (Finset.lt_inf'_iff hsf_ne).mpr fun v _ => hr_pos v
    refine ⟨m / 2, half_pos hm_pos, ?_⟩
    rintro z ⟨u, hu, hzu⟩
    obtain ⟨v, hvs, huv⟩ := mem_iUnion₂.mp (hscov hu)
    have hmv : m ≤ r v := Finset.inf'_le r (hs_fin.mem_toFinset.mpr hvs)
    have hz_ball : z ∈ ball v (2 * r v) := by
      rw [mem_ball] at huv ⊢
      have htri := dist_triangle z u v
      linarith
    exact hr_sub v (hsK hvs) hz_ball

/-! ### 2. Closed-Form 1D Piecewise-Linear Shear and Disc Isotopy -/

private def plShear (a b c m y : ℝ) : ℝ :=
  y + (m - b) * (max 0 (min (y - a) (b - a)) / (b - a) -
    max 0 (min (y - b) (c - b)) / (c - b))

private lemma plShear_self (a b c y : ℝ) : plShear a b c b y = y := by
  simp [plShear]

private lemma plShear_of_le_left {a b c m y : ℝ} (hab : a < b) (hbc : b < c) (hy : y ≤ a) :
    plShear a b c m y = y := by
  have h1 : y - a ≤ 0 := by linarith
  have h2 : y - b ≤ 0 := by linarith
  have hba : 0 < b - a := by linarith
  have hcb : 0 < c - b := by linarith
  have hmin1 : min (y - a) (b - a) = y - a := min_eq_left (by linarith)
  have hmin2 : min (y - b) (c - b) = y - b := min_eq_left (by linarith)
  simp [plShear, hmin1, hmin2, max_eq_left h1, max_eq_left h2]

private lemma plShear_of_ge_right {a b c m y : ℝ} (hab : a < b) (hbc : b < c) (hy : c ≤ y) :
    plShear a b c m y = y := by
  have hba : 0 < b - a := by linarith
  have hcb : 0 < c - b := by linarith
  have hmin1 : min (y - a) (b - a) = b - a := min_eq_right (by linarith)
  have hmin2 : min (y - b) (c - b) = c - b := min_eq_right (by linarith)
  simp [plShear, hmin1, hmin2, max_eq_right hba.le, max_eq_right hcb.le,
    div_self hba.ne', div_self hcb.ne']

private lemma plShear_of_mem_left {a b c m y : ℝ} (hab : a < b) (hbc : b < c)
    (hya : a ≤ y) (hyb : y ≤ b) :
    plShear a b c m y = a + (y - a) * (m - a) / (b - a) := by
  have hba : 0 < b - a := by linarith
  have hcb : 0 < c - b := by linarith
  have h1 : 0 ≤ y - a := by linarith
  have h2 : y - b ≤ 0 := by linarith
  have hmin1 : min (y - a) (b - a) = y - a := min_eq_left (by linarith)
  have hmin2 : min (y - b) (c - b) = y - b := min_eq_left (by linarith)
  simp only [plShear, hmin1, hmin2, max_eq_right h1, max_eq_left h2, zero_div, sub_zero]
  field_simp [hba.ne']
  ring

private lemma plShear_of_mem_right {a b c m y : ℝ} (hab : a < b) (hbc : b < c)
    (hyb : b ≤ y) (hyc : y ≤ c) :
    plShear a b c m y = m + (y - b) * (c - m) / (c - b) := by
  have hba : 0 < b - a := by linarith
  have hcb : 0 < c - b := by linarith
  have h2 : 0 ≤ y - b := by linarith
  have hmin1 : min (y - a) (b - a) = b - a := min_eq_right (by linarith)
  have hmin2 : min (y - b) (c - b) = y - b := min_eq_left (by linarith)
  simp only [plShear, hmin1, hmin2, max_eq_right hba.le, max_eq_right h2, div_self hba.ne']
  field_simp [hcb.ne']
  ring

private lemma plShear_mem_Icc_left {a b c m y : ℝ} (hab : a < b) (hbc : b < c) (ham : a < m)
    (hya : a ≤ y) (hyb : y ≤ b) :
    a ≤ plShear a b c m y ∧ plShear a b c m y ≤ m := by
  rw [plShear_of_mem_left hab hbc hya hyb]
  have hba : 0 < b - a := by linarith
  have hma : 0 < m - a := by linarith
  have hfrac0 : 0 ≤ (y - a) * (m - a) / (b - a) := by positivity
  have hfrac1 : (y - a) * (m - a) / (b - a) ≤ m - a := by
    rw [div_le_iff₀ hba]
    nlinarith
  exact ⟨by linarith, by linarith⟩

private lemma plShear_mem_Icc_right {a b c m y : ℝ} (hab : a < b) (hbc : b < c) (hmc : m < c)
    (hyb : b ≤ y) (hyc : y ≤ c) :
    m ≤ plShear a b c m y ∧ plShear a b c m y ≤ c := by
  rw [plShear_of_mem_right hab hbc hyb hyc]
  have hcb : 0 < c - b := by linarith
  have hcm : 0 < c - m := by linarith
  have hfrac0 : 0 ≤ (y - b) * (c - m) / (c - b) := by positivity
  have hfrac1 : (y - b) * (c - m) / (c - b) ≤ c - m := by
    rw [div_le_iff₀ hcb]
    nlinarith
  exact ⟨by linarith, by linarith⟩

private lemma plShear_left_inv {a b c m : ℝ} (hab : a < b) (hbc : b < c)
    (ham : a < m) (hmc : m < c) (y : ℝ) :
    plShear a m c b (plShear a b c m y) = y := by
  by_cases hya : y ≤ a
  · rw [plShear_of_le_left hab hbc hya, plShear_of_le_left ham hmc hya]
  · push Not at hya
    by_cases hyb : y ≤ b
    · have hmem := plShear_mem_Icc_left hab hbc ham hya.le hyb
      rw [plShear_of_mem_left ham hmc hmem.1 hmem.2, plShear_of_mem_left hab hbc hya.le hyb]
      have hba : b - a ≠ 0 := by linarith
      have hma : m - a ≠ 0 := by linarith
      field_simp [hba, hma]
      ring
    · push Not at hyb
      by_cases hyc : y ≤ c
      · have hmem := plShear_mem_Icc_right hab hbc hmc hyb.le hyc
        rw [plShear_of_mem_right ham hmc hmem.1 hmem.2, plShear_of_mem_right hab hbc hyb.le hyc]
        have hcb : c - b ≠ 0 := by linarith
        have hcm : c - m ≠ 0 := by linarith
        field_simp [hcb, hcm]
        ring
      · push Not at hyc
        rw [plShear_of_ge_right hab hbc hyc.le, plShear_of_ge_right ham hmc hyc.le]

private def discShearSupport (x₁ ρ : ℝ) : Set ℂ :=
  {z : ℂ | |z.re| ≤ x₁ ∧ -Real.sqrt (1 - z.re ^ 2) ≤ z.im ∧
    z.im ≤ Real.sqrt (1 - z.re ^ 2) + ρ}

private lemma exists_discShearIsotopy {x₀ x₁ η ρ : ℝ}
    (hx₀ : 0 < x₀) (hx₀₁ : x₀ < x₁) (hx₁ : x₁ < 1)
    (hη₀ : 0 < η) (hη : η < 2 * Real.sqrt (1 - x₁ ^ 2)) (hρ : 0 < ρ) :
    ∃ Ψ : TauCeti.AmbientIsotopy ℂ,
      (∀ (t : I) (z : ℂ), z ∉ discShearSupport x₁ ρ → Ψ.toContinuousMap (t, z) = z) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1,
        Ψ.final z ∈ closedBall (0 : ℂ) 1 ∧
        (x₀ ≤ |(Ψ.final z).re| ∨
          (Ψ.final z).im ≤ -Real.sqrt (1 - (Ψ.final z).re ^ 2) + η)) := by
  let r : ℝ → ℝ := fun x => Real.sqrt (max (1 - x₁ ^ 2) (1 - x ^ 2))
  let χ : ℝ → ℝ := fun x => max 0 (min 1 ((x₁ - |x|) / (x₁ - x₀)))
  let a : ℝ → ℝ := fun x => -r x
  let b : ℝ → ℝ := fun x => r x
  let c : ℝ → ℝ := fun x => r x + ρ
  let m : I → ℝ → ℝ := fun t x =>
    (1 - (t : ℝ) * χ x) * b x + ((t : ℝ) * χ x) * (a x + η)
  have h1x₁ : 0 < 1 - x₁ ^ 2 := by nlinarith
  have hsqrt_pos : 0 < Real.sqrt (1 - x₁ ^ 2) := Real.sqrt_pos.mpr h1x₁
  have hr_ge : ∀ x, Real.sqrt (1 - x₁ ^ 2) ≤ r x := fun x =>
    Real.sqrt_le_sqrt (le_max_left _ _)
  have hr_pos : ∀ x, 0 < r x := fun x => lt_of_lt_of_le hsqrt_pos (hr_ge x)
  have hr_eq : ∀ x, |x| ≤ x₁ → r x = Real.sqrt (1 - x ^ 2) := fun x hx => by
    have hsq : x ^ 2 ≤ x₁ ^ 2 := by
      have habs := sq_abs x
      nlinarith [abs_nonneg x]
    simp only [r, max_eq_right (by linarith : 1 - x₁ ^ 2 ≤ 1 - x ^ 2)]
  have hχ_bounds : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1 := fun x =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hχ_one : ∀ x, |x| ≤ x₀ → χ x = 1 := fun x hx => by
    have hge : 1 ≤ (x₁ - |x|) / (x₁ - x₀) := by
      rw [le_div_iff₀ (by linarith : 0 < x₁ - x₀)]
      linarith
    simp [χ, min_eq_left hge]
  have hχ_zero : ∀ x, x₁ ≤ |x| → χ x = 0 := fun x hx => by
    have hle : (x₁ - |x|) / (x₁ - x₀) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    have hmin : min 1 ((x₁ - |x|) / (x₁ - x₀)) = (x₁ - |x|) / (x₁ - x₀) :=
      min_eq_right (by linarith)
    simp [χ, hmin, max_eq_left hle]
  have hab : ∀ x, a x < b x := fun x => by dsimp only [a, b]; linarith [hr_pos x]
  have hbc : ∀ x, b x < c x := fun x => by dsimp only [b, c]; linarith
  have hm_bounds : ∀ (t : I) (x : ℝ), a x + η ≤ m t x ∧ m t x ≤ b x := fun t x => by
    have hs0 : 0 ≤ (t : ℝ) * χ x := mul_nonneg (unitInterval.nonneg t) (hχ_bounds x).1
    have hs1 : (t : ℝ) * χ x ≤ 1 := by
      calc (t : ℝ) * χ x ≤ 1 * 1 :=
            mul_le_mul (unitInterval.le_one t) (hχ_bounds x).2 (hχ_bounds x).1 zero_le_one
        _ = 1 := one_mul 1
    have hba_gt : a x + η < b x := by
      dsimp only [a, b]
      linarith [hr_ge x]
    constructor <;> dsimp only [m] <;> nlinarith
  have ham : ∀ (t : I) (x : ℝ), a x < m t x := fun t x => by linarith [(hm_bounds t x).1]
  have hmc : ∀ (t : I) (x : ℝ), m t x < c x := fun t x => by
    linarith [(hm_bounds t x).2, hbc x]
  have hr_cont : Continuous r :=
    Real.continuous_sqrt.comp (continuous_const.max (continuous_const.sub (continuous_id.pow 2)))
  have hχ_cont : Continuous χ :=
    continuous_const.max
      (continuous_const.min ((continuous_const.sub continuous_abs).div_const _))
  have ha_cont : Continuous a := hr_cont.neg
  have hb_cont : Continuous b := hr_cont
  have hc_cont : Continuous c := hr_cont.add continuous_const
  have hm_cont : Continuous (fun p : I × ℂ => m p.1 p.2.re) := by
    have htχ : Continuous (fun p : I × ℂ => (p.1 : ℝ) * χ p.2.re) :=
      (continuous_subtype_val.comp continuous_fst).mul
        (hχ_cont.comp (Complex.continuous_re.comp continuous_snd))
    have hre_snd : Continuous (fun p : I × ℂ => p.2.re) :=
      Complex.continuous_re.comp continuous_snd
    exact ((continuous_const.sub htχ).mul (hb_cont.comp hre_snd)).add
      (htχ.mul ((ha_cont.comp hre_snd).add continuous_const))
  have hpl_cont : ∀ (f₁ f₂ f₃ f₄ f₅ : I × ℂ → ℝ),
      Continuous f₁ → Continuous f₂ → Continuous f₃ → Continuous f₄ → Continuous f₅ →
      (∀ p, f₂ p - f₁ p ≠ 0) → (∀ p, f₃ p - f₂ p ≠ 0) →
      Continuous (fun p => plShear (f₁ p) (f₂ p) (f₃ p) (f₄ p) (f₅ p)) := by
    intro f₁ f₂ f₃ f₄ f₅ h₁ h₂ h₃ h₄ h₅ hne₁ hne₂
    unfold plShear
    exact h₅.add ((h₄.sub h₂).mul
      (((continuous_const.max ((h₅.sub h₁).min (h₂.sub h₁))).div (h₂.sub h₁) hne₁).sub
        ((continuous_const.max ((h₅.sub h₂).min (h₃.sub h₂))).div (h₃.sub h₂) hne₂)))
  let F : I × ℂ → ℂ := fun p =>
    (p.2.re : ℂ) +
      (plShear (a p.2.re) (b p.2.re) (c p.2.re) (m p.1 p.2.re) p.2.im : ℂ) * Complex.I
  let G : I × ℂ → ℂ := fun p =>
    (p.2.re : ℂ) +
      (plShear (a p.2.re) (m p.1 p.2.re) (c p.2.re) (b p.2.re) p.2.im : ℂ) * Complex.I
  have hF_re : ∀ p : I × ℂ, (F p).re = p.2.re := fun p => by simp [F]
  have hF_im : ∀ p : I × ℂ,
      (F p).im = plShear (a p.2.re) (b p.2.re) (c p.2.re) (m p.1 p.2.re) p.2.im := fun p => by
    simp [F]
  have hG_re : ∀ p : I × ℂ, (G p).re = p.2.re := fun p => by simp [G]
  have hG_im : ∀ p : I × ℂ,
      (G p).im = plShear (a p.2.re) (m p.1 p.2.re) (c p.2.re) (b p.2.re) p.2.im := fun p => by
    simp [G]
  have hF_cont : Continuous F := by
    have hre : Continuous (fun p : I × ℂ => p.2.re) := Complex.continuous_re.comp continuous_snd
    have him : Continuous (fun p : I × ℂ => p.2.im) := Complex.continuous_im.comp continuous_snd
    have hshear := hpl_cont (fun p => a p.2.re) (fun p => b p.2.re) (fun p => c p.2.re)
      (fun p => m p.1 p.2.re) (fun p => p.2.im)
      (ha_cont.comp hre) (hb_cont.comp hre) (hc_cont.comp hre) hm_cont him
      (fun p => by linarith [hab p.2.re]) (fun p => by linarith [hbc p.2.re])
    exact (Complex.continuous_ofReal.comp hre).add
      ((Complex.continuous_ofReal.comp hshear).mul continuous_const)
  have hG_cont : Continuous G := by
    have hre : Continuous (fun p : I × ℂ => p.2.re) := Complex.continuous_re.comp continuous_snd
    have him : Continuous (fun p : I × ℂ => p.2.im) := Complex.continuous_im.comp continuous_snd
    have hshear := hpl_cont (fun p => a p.2.re) (fun p => m p.1 p.2.re) (fun p => c p.2.re)
      (fun p => b p.2.re) (fun p => p.2.im)
      (ha_cont.comp hre) hm_cont (hc_cont.comp hre) (hb_cont.comp hre) him
      (fun p => by linarith [ham p.1 p.2.re]) (fun p => by linarith [hmc p.1 p.2.re])
    exact (Complex.continuous_ofReal.comp hre).add
      ((Complex.continuous_ofReal.comp hshear).mul continuous_const)
  let totalH : (I × ℂ) ≃ₜ (I × ℂ) :=
    { toFun := fun p => (p.1, F p)
      invFun := fun p => (p.1, G p)
      left_inv := fun p => by
        refine Prod.ext rfl ?_
        apply Complex.ext
        · rw [hG_re, hF_re]
        · rw [hG_im, hF_re, hF_im]
          exact plShear_left_inv (hab p.2.re) (hbc p.2.re) (ham p.1 p.2.re) (hmc p.1 p.2.re) p.2.im
      right_inv := fun p => by
        refine Prod.ext rfl ?_
        apply Complex.ext
        · rw [hF_re, hG_re]
        · rw [hF_im, hG_re, hG_im]
          exact plShear_left_inv (ham p.1 p.2.re) (hmc p.1 p.2.re) (hab p.2.re) (hbc p.2.re) p.2.im
      continuous_toFun := continuous_fst.prodMk hF_cont
      continuous_invFun := continuous_fst.prodMk hG_cont }
  let Ψ : TauCeti.AmbientIsotopy ℂ :=
    { toContinuousMap := ⟨F, hF_cont⟩
      isHomeomorph_total' := totalH.isHomeomorph
      map_zero_left' := fun z => by
        apply Complex.ext
        · exact hF_re (0, z)
        · rw [hF_im]
          have hm0 : m 0 z.re = b z.re := by simp [m]
          rw [hm0, plShear_self] }
  refine ⟨Ψ, ?_, ?_⟩
  · intro t z hz
    apply Complex.ext
    · exact hF_re (t, z)
    · change (F (t, z)).im = z.im
      rw [hF_im]
      by_cases hx : |z.re| ≤ x₁
      · have hreq : r z.re = Real.sqrt (1 - z.re ^ 2) := hr_eq z.re hx
        simp only [discShearSupport, mem_ofPred_eq, hx, true_and, not_and_or, not_le] at hz
        rcases hz with hlt | hgt
        · exact plShear_of_le_left (hab z.re) (hbc z.re) (by dsimp only [a]; linarith)
        · exact plShear_of_ge_right (hab z.re) (hbc z.re) (by dsimp only [c]; linarith)
      · push Not at hx
        have hmt : m t z.re = b z.re := by
          simp [m, hχ_zero z.re hx.le]
        rw [hmt, plShear_self]
  · intro z hz
    have hnorm : z.re ^ 2 + z.im ^ 2 ≤ 1 := by
      have h1 : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.mp hz
      have h2 : ‖z‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg z]
      rw [Complex.sq_norm, Complex.normSq_apply] at h2
      nlinarith [sq z.re, sq z.im]
    have hzre_abs : |z.re| ≤ 1 := by
      have hsq : z.re ^ 2 ≤ 1 := by nlinarith [sq_nonneg z.im]
      exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
    have hfre : (Ψ.final z).re = z.re := by
      rw [TauCeti.AmbientIsotopy.final_apply]
      exact hF_re (1, z)
    have hfim : (Ψ.final z).im = plShear (a z.re) (b z.re) (c z.re) (m 1 z.re) z.im := by
      rw [TauCeti.AmbientIsotopy.final_apply]
      exact hF_im (1, z)
    by_cases hle1 : |z.re| ≤ x₁
    · have hreq : r z.re = Real.sqrt (1 - z.re ^ 2) := hr_eq z.re hle1
      have hzim_sq : z.im ^ 2 ≤ 1 - z.re ^ 2 := by linarith
      have hzim_abs : |z.im| ≤ Real.sqrt (1 - z.re ^ 2) := by
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt hzim_sq
      have hya : a z.re ≤ z.im := by
        dsimp only [a]; rw [hreq]; exact (abs_le.mp hzim_abs).1
      have hyb : z.im ≤ b z.re := by
        dsimp only [b]; rw [hreq]; exact (abs_le.mp hzim_abs).2
      have hmem := plShear_mem_Icc_left (hab z.re) (hbc z.re) (ham 1 z.re) hya hyb
      have hmem_b : (Ψ.final z).im ≤ Real.sqrt (1 - z.re ^ 2) := by
        rw [hfim, ← hreq]
        exact le_trans hmem.2 (hm_bounds 1 z.re).2
      have hmem_a : -Real.sqrt (1 - z.re ^ 2) ≤ (Ψ.final z).im := by
        rw [hfim, ← hreq]
        exact hmem.1
      have hcl : Ψ.final z ∈ closedBall (0 : ℂ) 1 := by
        rw [mem_closedBall_zero_iff]
        have hsq : (Ψ.final z).re ^ 2 + (Ψ.final z).im ^ 2 ≤ 1 := by
          rw [hfre]
          have himsq : (Ψ.final z).im ^ 2 ≤ (Real.sqrt (1 - z.re ^ 2)) ^ 2 := by
            have habs : |(Ψ.final z).im| ≤ Real.sqrt (1 - z.re ^ 2) :=
              abs_le.mpr ⟨hmem_a, hmem_b⟩
            nlinarith [sq_abs (Ψ.final z).im, Real.sqrt_nonneg (1 - z.re ^ 2)]
          rw [Real.sq_sqrt (by nlinarith [sq_nonneg z.im])] at himsq
          linarith
        have hn2 : ‖Ψ.final z‖ ^ 2 ≤ 1 := by
          rw [Complex.sq_norm, Complex.normSq_apply]
          nlinarith [sq (Ψ.final z).re, sq (Ψ.final z).im]
        nlinarith [norm_nonneg (Ψ.final z)]
      refine ⟨hcl, ?_⟩
      by_cases hle0 : |z.re| ≤ x₀
      · right
        rw [hfim, hfre, ← hreq]
        have hm1 : m 1 z.re = a z.re + η := by
          simp [m, hχ_one z.re hle0]
        calc plShear (a z.re) (b z.re) (c z.re) (m 1 z.re) z.im
            ≤ m 1 z.re := hmem.2
          _ = -r z.re + η := hm1
      · left
        rw [hfre]
        linarith
    · push Not at hle1
      have hfix : Ψ.final z = z := by
        apply Complex.ext
        · exact hfre
        · rw [hfim]
          have hm1 : m 1 z.re = b z.re := by simp [m, hχ_zero z.re hle1.le]
          rw [hm1, plShear_self]
      rw [hfix]
      exact ⟨hz, Or.inl (by linarith)⟩

/-! ### 3. Normalized Schoenflies Homeomorphism for a Bigon -/

private def upperSemi : Set ℂ := {u : ℂ | ‖u‖ = 1 ∧ 0 ≤ u.im}

private def lowerSemi : Set ℂ := {u : ℂ | ‖u‖ = 1 ∧ u.im ≤ 0}

private lemma upperSemi_union_lowerSemi :
    upperSemi ∪ lowerSemi = sphere (0 : ℂ) 1 := by
  ext u
  simp only [upperSemi, lowerSemi, mem_union, mem_ofPred_eq, mem_sphere_zero_iff_norm]
  constructor
  · rintro (⟨h, -⟩ | ⟨h, -⟩) <;> exact h
  · intro h
    rcases le_total 0 u.im with hle | hle
    · exact Or.inl ⟨h, hle⟩
    · exact Or.inr ⟨h, hle⟩

private lemma isClosed_upperSemi : IsClosed upperSemi :=
  (isClosed_eq continuous_norm continuous_const).inter
    (isClosed_le continuous_const Complex.continuous_im)

private lemma isClosed_lowerSemi : IsClosed lowerSemi :=
  (isClosed_eq continuous_norm continuous_const).inter
    (isClosed_le Complex.continuous_im continuous_const)

private lemma mem_upperSemi_inter_lowerSemi {u : ℂ} (h₁ : u ∈ upperSemi) (h₂ : u ∈ lowerSemi) :
    u = -1 ∨ u = 1 := by
  have him : u.im = 0 := le_antisymm h₂.2 h₁.2
  have hsq : u.re ^ 2 = 1 := by
    have h1 : ‖u‖ ^ 2 = 1 := by rw [h₁.1, one_pow]
    rw [Complex.sq_norm, Complex.normSq_apply, him] at h1
    nlinarith [sq u.re]
  rcases sq_eq_one_iff.mp hsq with hre | hre
  · right; exact Complex.ext (by simp [hre]) (by simp [him])
  · left; exact Complex.ext (by simp [hre]) (by simp [him])

private def upperSemiEquivI : ↥upperSemi ≃ₜ I :=
  { toFun := fun u => ⟨(u.1.re + 1) / 2, by
      have hre : |u.1.re| ≤ 1 := by
        calc |u.1.re| ≤ ‖u.1‖ := Complex.abs_re_le_norm u.1
          _ = 1 := u.2.1
      have habs := abs_le.mp hre
      constructor <;> linarith⟩
    invFun := fun s => ⟨((2 * (s : ℝ) - 1 : ℝ) : ℂ) +
        ((Real.sqrt (1 - (2 * (s : ℝ) - 1) ^ 2) : ℝ) : ℂ) * Complex.I, by
      have hs0 : 0 ≤ (s : ℝ) := unitInterval.nonneg s
      have hs1 : (s : ℝ) ≤ 1 := unitInterval.le_one s
      have hrad : 0 ≤ 1 - (2 * (s : ℝ) - 1) ^ 2 := by nlinarith
      constructor
      · have hns : Complex.normSq (((2 * (s : ℝ) - 1 : ℝ) : ℂ) +
            ((Real.sqrt (1 - (2 * (s : ℝ) - 1) ^ 2) : ℝ) : ℂ) * Complex.I) = 1 := by
          rw [Complex.normSq_apply]
          simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
            Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im,
            Complex.mul_im, zero_add]
          have hsq : Real.sqrt (1 - (2 * (s : ℝ) - 1) ^ 2) *
              Real.sqrt (1 - (2 * (s : ℝ) - 1) ^ 2) = 1 - (2 * (s : ℝ) - 1) ^ 2 :=
            Real.mul_self_sqrt hrad
          linarith [sq (2 * (s : ℝ) - 1)]
        rw [Complex.norm_def, hns, Real.sqrt_one]
      · simp [Real.sqrt_nonneg]⟩
    left_inv := fun u => by
      apply Subtype.ext
      apply Complex.ext
      · simp; ring
      · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, mul_zero,
          Complex.ofReal_re, Complex.I_im, mul_one, zero_add, add_zero]
        have hre_eq : 2 * ((u.1.re + 1) / 2) - 1 = u.1.re := by ring
        rw [hre_eq]
        have hsq : u.1.re ^ 2 + u.1.im ^ 2 = 1 := by
          have h1 : ‖u.1‖ ^ 2 = 1 := by rw [u.2.1, one_pow]
          rw [Complex.sq_norm, Complex.normSq_apply] at h1
          nlinarith [sq u.1.re, sq u.1.im]
        have h1 : 1 - u.1.re ^ 2 = u.1.im ^ 2 := by linarith
        rw [h1, Real.sqrt_sq u.2.2]
    right_inv := fun s => by
      apply Subtype.ext
      simp
    continuous_toFun := by
      apply Continuous.subtype_mk
      exact ((Complex.continuous_re.comp continuous_subtype_val).add
        continuous_const).div_const 2
    continuous_invFun := by
      have h1 : Continuous (fun s : I => (2 * (s : ℝ) - 1 : ℝ)) :=
        (continuous_const.mul continuous_subtype_val).sub continuous_const
      have h2 : Continuous (fun s : I => Real.sqrt (1 - (2 * (s : ℝ) - 1) ^ 2)) :=
        Real.continuous_sqrt.comp (continuous_const.sub (h1.pow 2))
      exact ((Complex.continuous_ofReal.comp h1).add
        ((Complex.continuous_ofReal.comp h2).mul continuous_const)).subtype_mk _ }

private def lowerSemiEquivI : ↥lowerSemi ≃ₜ I :=
  { toFun := fun u => ⟨(u.1.re + 1) / 2, by
      have hre : |u.1.re| ≤ 1 := by
        calc |u.1.re| ≤ ‖u.1‖ := Complex.abs_re_le_norm u.1
          _ = 1 := u.2.1
      have habs := abs_le.mp hre
      constructor <;> linarith⟩
    invFun := fun s => ⟨((2 * (s : ℝ) - 1 : ℝ) : ℂ) +
        ((-Real.sqrt (1 - (2 * (s : ℝ) - 1) ^ 2) : ℝ) : ℂ) * Complex.I, by
      have hs0 : 0 ≤ (s : ℝ) := unitInterval.nonneg s
      have hs1 : (s : ℝ) ≤ 1 := unitInterval.le_one s
      have hrad : 0 ≤ 1 - (2 * (s : ℝ) - 1) ^ 2 := by nlinarith
      constructor
      · have hns : Complex.normSq (((2 * (s : ℝ) - 1 : ℝ) : ℂ) +
            ((-Real.sqrt (1 - (2 * (s : ℝ) - 1) ^ 2) : ℝ) : ℂ) * Complex.I) = 1 := by
          rw [Complex.normSq_apply]
          simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
            Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im,
            Complex.mul_im, zero_add]
          have hsq : Real.sqrt (1 - (2 * (s : ℝ) - 1) ^ 2) *
              Real.sqrt (1 - (2 * (s : ℝ) - 1) ^ 2) = 1 - (2 * (s : ℝ) - 1) ^ 2 :=
            Real.mul_self_sqrt hrad
          linarith [sq (2 * (s : ℝ) - 1)]
        rw [Complex.norm_def, hns, Real.sqrt_one]
      · simp [Real.sqrt_nonneg]⟩
    left_inv := fun u => by
      apply Subtype.ext
      apply Complex.ext
      · simp; ring
      · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, mul_zero,
          Complex.ofReal_re, Complex.I_im, mul_one, zero_add, add_zero]
        have hre_eq : 2 * ((u.1.re + 1) / 2) - 1 = u.1.re := by ring
        rw [hre_eq]
        have hsq : u.1.re ^ 2 + u.1.im ^ 2 = 1 := by
          have h1 : ‖u.1‖ ^ 2 = 1 := by rw [u.2.1, one_pow]
          rw [Complex.sq_norm, Complex.normSq_apply] at h1
          nlinarith [sq u.1.re, sq u.1.im]
        have h1 : 1 - u.1.re ^ 2 = (-u.1.im) ^ 2 := by linarith
        rw [h1, Real.sqrt_sq (by linarith [u.2.2]), neg_neg]
    right_inv := fun s => by
      apply Subtype.ext
      simp
    continuous_toFun := by
      apply Continuous.subtype_mk
      exact ((Complex.continuous_re.comp continuous_subtype_val).add
        continuous_const).div_const 2
    continuous_invFun := by
      have h1 : Continuous (fun s : I => (2 * (s : ℝ) - 1 : ℝ)) :=
        (continuous_const.mul continuous_subtype_val).sub continuous_const
      have h2 : Continuous (fun s : I => -Real.sqrt (1 - (2 * (s : ℝ) - 1) ^ 2)) :=
        (Real.continuous_sqrt.comp (continuous_const.sub (h1.pow 2))).neg
      exact ((Complex.continuous_ofReal.comp h1).add
        ((Complex.continuous_ofReal.comp h2).mul continuous_const)).subtype_mk _ }

private lemma isJordanCurve_upperBigon {γ : ℝ → ℂ} (hγ_cont : Continuous γ)
    (hγ_inj : Injective γ) {t₁ t₂ y : ℝ} (ht : t₁ < t₂)
    (hy₁ : (γ t₁).im = y) (hy₂ : (γ t₂).im = y)
    (hgt : ∀ t ∈ Ioo t₁ t₂, y < (γ t).im) :
    TauCeti.IsJordanCurve (γ '' Icc t₁ t₂ ∪ segment ℝ (γ t₁) (γ t₂)) := by
  let α : Path (γ t₁) (γ t₂) :=
    { toFun := fun s : I => γ ((1 - (s : ℝ)) * t₁ + (s : ℝ) * t₂)
      continuous_toFun := hγ_cont.comp
        (((continuous_const.sub continuous_subtype_val).mul continuous_const).add
          (continuous_subtype_val.mul continuous_const))
      source' := by simp
      target' := by simp }
  let β : Path (γ t₁) (γ t₂) :=
    { toFun := fun s : I => (1 - (s : ℝ)) • γ t₁ + (s : ℝ) • γ t₂
      continuous_toFun :=
        ((continuous_const.sub continuous_subtype_val).smul continuous_const).add
          (continuous_subtype_val.smul continuous_const)
      source' := by simp
      target' := by simp }
  have hα_inj : Injective α := fun s₁ s₂ h => by
    have h1 := hγ_inj h
    apply Subtype.ext
    have hdiff : ((s₁ : ℝ) - (s₂ : ℝ)) * (t₂ - t₁) = 0 := by linarith
    have h0 := (mul_eq_zero.mp hdiff).resolve_right (by linarith)
    linarith
  have hpq : γ t₁ ≠ γ t₂ := fun h => ht.ne (hγ_inj h)
  have hβ_inj : Injective β := fun s₁ s₂ h => by
    apply Subtype.ext
    have h1 : ((s₁ : ℝ) - (s₂ : ℝ)) • (γ t₂ - γ t₁) = 0 := by
      have : (1 - (s₁ : ℝ)) • γ t₁ + (s₁ : ℝ) • γ t₂ -
          ((1 - (s₂ : ℝ)) • γ t₁ + (s₂ : ℝ) • γ t₂) = 0 := sub_eq_zero.mpr h
      calc ((s₁ : ℝ) - (s₂ : ℝ)) • (γ t₂ - γ t₁)
          = (1 - (s₁ : ℝ)) • γ t₁ + (s₁ : ℝ) • γ t₂ -
              ((1 - (s₂ : ℝ)) • γ t₁ + (s₂ : ℝ) • γ t₂) := by module
        _ = 0 := this
    rcases smul_eq_zero.mp h1 with hs | hd
    · linarith
    · exact False.elim (hpq (sub_eq_zero.mp hd).symm)
  have hα_range : range α = γ '' Icc t₁ t₂ := by
    ext z
    constructor
    · rintro ⟨s, rfl⟩
      refine ⟨(1 - (s : ℝ)) * t₁ + (s : ℝ) * t₂, ⟨?_, ?_⟩, rfl⟩
      · nlinarith [unitInterval.nonneg s, unitInterval.le_one s]
      · nlinarith [unitInterval.nonneg s, unitInterval.le_one s]
    · rintro ⟨t, ⟨ht1, ht2⟩, rfl⟩
      let s : I := ⟨(t - t₁) / (t₂ - t₁),
        div_nonneg (by linarith) (by linarith),
        (div_le_one (by linarith)).mpr (by linarith)⟩
      refine ⟨s, ?_⟩
      change γ ((1 - (t - t₁) / (t₂ - t₁)) * t₁ + (t - t₁) / (t₂ - t₁) * t₂) = γ t
      congr 1
      have hne : t₂ - t₁ ≠ 0 := by linarith
      field_simp [hne]
      ring
  have hβ_range : range β = segment ℝ (γ t₁) (γ t₂) := by
    rw [segment_eq_image]
    ext z
    constructor
    · rintro ⟨s, rfl⟩
      exact ⟨(s : ℝ), ⟨unitInterval.nonneg s, unitInterval.le_one s⟩, rfl⟩
    · rintro ⟨s, hs, rfl⟩
      exact ⟨⟨s, hs⟩, rfl⟩
  have hinter : range α ∩ range β = {γ t₁, γ t₂} := by
    ext z
    constructor
    · rintro ⟨⟨s, rfl⟩, ⟨u, hu⟩⟩
      have him_β : (β u).im = y := by
        simp [β, hy₁, hy₂]
        ring
      have him_α : (α s).im = y := by rw [← hu, him_β]
      by_cases hs0 : (s : ℝ) = 0
      · left; change γ ((1 - (s : ℝ)) * t₁ + (s : ℝ) * t₂) = γ t₁; simp [hs0]
      · by_cases hs1 : (s : ℝ) = 1
        · right; change γ ((1 - (s : ℝ)) * t₁ + (s : ℝ) * t₂) = γ t₂; simp [hs1]
        · have hs0' : 0 < (s : ℝ) := lt_of_le_of_ne (unitInterval.nonneg s) (Ne.symm hs0)
          have hs1' : (s : ℝ) < 1 := lt_of_le_of_ne (unitInterval.le_one s) hs1
          have hmem : (1 - (s : ℝ)) * t₁ + (s : ℝ) * t₂ ∈ Ioo t₁ t₂ :=
            ⟨by nlinarith, by nlinarith⟩
          exact False.elim ((hgt _ hmem).ne' him_α)
    · rintro (rfl | rfl)
      · exact ⟨⟨0, α.source⟩, ⟨0, β.source⟩⟩
      · exact ⟨⟨1, α.target⟩, ⟨1, β.target⟩⟩
  rw [← hα_range, ← hβ_range]
  exact TauCeti.isJordanCurve_range_union_range_of_inter_eq_pair hα_inj hβ_inj hinter

private lemma exists_normalized_schoenflies_upperBigon {γ : ℝ → ℂ} (hγ_cont : Continuous γ)
    (hγ_inj : Injective γ) {t₁ t₂ y : ℝ} (ht : t₁ < t₂)
    (hy₁ : (γ t₁).im = y) (hy₂ : (γ t₂).im = y)
    (hgt : ∀ t ∈ Ioo t₁ t₂, y < (γ t).im) :
    ∃ e : ℂ ≃ₜ ℂ,
      e '' closedBall 0 1 = TauCeti.filledHull (γ '' Icc t₁ t₂ ∪ segment ℝ (γ t₁) (γ t₂)) ∧
      (∀ u ∈ upperSemi, |u.re| < 1 → e u ∈ γ '' Ioo t₁ t₂) ∧
      (∀ u ∈ lowerSemi, e u ∈ segment ℝ (γ t₁) (γ t₂)) := by
  set B : Set ℂ := γ '' Icc t₁ t₂ ∪ segment ℝ (γ t₁) (γ t₂)
  have hB : TauCeti.IsJordanCurve B := isJordanCurve_upperBigon hγ_cont hγ_inj ht hy₁ hy₂ hgt
  obtain ⟨e₁, he₁_sph, -, he₁_cl⟩ := hB.exists_homeomorph_image_sphere
  let α : I → ℂ := fun s => γ ((1 - (s : ℝ)) * t₁ + (s : ℝ) * t₂)
  let β : I → ℂ := fun s => (1 - (s : ℝ)) • γ t₁ + (s : ℝ) • γ t₂
  have hα_cont : Continuous α := hγ_cont.comp
    (((continuous_const.sub continuous_subtype_val).mul continuous_const).add
      (continuous_subtype_val.mul continuous_const))
  have hβ_cont : Continuous β :=
    ((continuous_const.sub continuous_subtype_val).smul continuous_const).add
      (continuous_subtype_val.smul continuous_const)
  have hα_inj : Injective α := fun s₁ s₂ h => by
    have h1 := hγ_inj h
    apply Subtype.ext
    have hdiff : ((s₁ : ℝ) - (s₂ : ℝ)) * (t₂ - t₁) = 0 := by linarith
    have h0 := (mul_eq_zero.mp hdiff).resolve_right (by linarith)
    linarith
  have hpq : γ t₁ ≠ γ t₂ := fun h => ht.ne (hγ_inj h)
  have hβ_inj : Injective β := fun s₁ s₂ h => by
    apply Subtype.ext
    have h1 : ((s₁ : ℝ) - (s₂ : ℝ)) • (γ t₂ - γ t₁) = 0 := by
      have : (1 - (s₁ : ℝ)) • γ t₁ + (s₁ : ℝ) • γ t₂ -
          ((1 - (s₂ : ℝ)) • γ t₁ + (s₂ : ℝ) • γ t₂) = 0 := sub_eq_zero.mpr h
      calc ((s₁ : ℝ) - (s₂ : ℝ)) • (γ t₂ - γ t₁)
          = (1 - (s₁ : ℝ)) • γ t₁ + (s₁ : ℝ) • γ t₂ -
              ((1 - (s₂ : ℝ)) • γ t₁ + (s₂ : ℝ) • γ t₂) := by module
        _ = 0 := this
    rcases smul_eq_zero.mp h1 with hs | hd
    · linarith
    · exact False.elim (hpq (sub_eq_zero.mp hd).symm)
  have hα_mem : ∀ s : I, α s ∈ γ '' Icc t₁ t₂ := fun s =>
    ⟨(1 - (s : ℝ)) * t₁ + (s : ℝ) * t₂,
      ⟨by nlinarith [unitInterval.nonneg s, unitInterval.le_one s],
       by nlinarith [unitInterval.nonneg s, unitInterval.le_one s]⟩, rfl⟩
  have hβ_mem : ∀ s : I, β s ∈ segment ℝ (γ t₁) (γ t₂) := fun s => by
    rw [segment_eq_image]
    exact ⟨(s : ℝ), ⟨unitInterval.nonneg s, unitInterval.le_one s⟩, rfl⟩
  have hα_bij : Bijective (fun s : I => (⟨α s, hα_mem s⟩ : ↥(γ '' Icc t₁ t₂))) := by
    refine ⟨fun s₁ s₂ h => hα_inj (congrArg Subtype.val h), fun z => ?_⟩
    obtain ⟨t, ⟨ht1, ht2⟩, htz⟩ := z.2
    let s : I := ⟨(t - t₁) / (t₂ - t₁),
      div_nonneg (by linarith) (by linarith),
      (div_le_one (by linarith)).mpr (by linarith)⟩
    refine ⟨s, Subtype.ext ?_⟩
    change γ ((1 - (t - t₁) / (t₂ - t₁)) * t₁ + (t - t₁) / (t₂ - t₁) * t₂) = z.1
    rw [← htz]
    congr 1
    have hne : t₂ - t₁ ≠ 0 := by linarith
    field_simp [hne]
    ring
  have hβ_bij : Bijective (fun s : I => (⟨β s, hβ_mem s⟩ : ↥(segment ℝ (γ t₁) (γ t₂)))) := by
    refine ⟨fun s₁ s₂ h => hβ_inj (congrArg Subtype.val h), fun ⟨z, hz⟩ => ?_⟩
    rw [segment_eq_image] at hz
    obtain ⟨s, hs, hsz⟩ := hz
    exact ⟨⟨s, hs⟩, Subtype.ext hsz⟩
  let eα : I ≃ₜ ↥(γ '' Icc t₁ t₂) :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ hα_bij) (hα_cont.subtype_mk hα_mem)
  let eβ : I ≃ₜ ↥(segment ℝ (γ t₁) (γ t₂)) :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ hβ_bij) (hβ_cont.subtype_mk hβ_mem)
  let φ₁ : ↥upperSemi ≃ₜ ↥(γ '' Icc t₁ t₂) := upperSemiEquivI.trans eα
  let φ₂ : ↥lowerSemi ≃ₜ ↥(segment ℝ (γ t₁) (γ t₂)) := lowerSemiEquivI.trans eβ
  have hφ₁_val : ∀ u : ↥upperSemi,
      (φ₁ u : ℂ) = γ ((1 - (u.1.re + 1) / 2) * t₁ + (u.1.re + 1) / 2 * t₂) := fun _ => rfl
  have hφ₂_val : ∀ u : ↥lowerSemi,
      (φ₂ u : ℂ) = (1 - (u.1.re + 1) / 2) • γ t₁ + ((u.1.re + 1) / 2) • γ t₂ := fun _ => rfl
  have hcl₁ : IsClosed (γ '' Icc t₁ t₂) := (isCompact_Icc.image hγ_cont).isClosed
  have hcl₂ : IsClosed (segment ℝ (γ t₁) (γ t₂)) := by
    rw [segment_eq_image]
    exact (isCompact_Icc.image
      (((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const))).isClosed
  have hφ_agree : ∀ u (h₁ : u ∈ upperSemi) (h₂ : u ∈ lowerSemi),
      (φ₁ ⟨u, h₁⟩ : ℂ) = (φ₂ ⟨u, h₂⟩ : ℂ) := by
    intro u h₁ h₂
    rw [hφ₁_val, hφ₂_val]
    rcases mem_upperSemi_inter_lowerSemi h₁ h₂ with rfl | rfl <;> simp
  have hφ_inv : ∀ z (h₁ : z ∈ γ '' Icc t₁ t₂) (h₂ : z ∈ segment ℝ (γ t₁) (γ t₂)),
      (φ₁.symm ⟨z, h₁⟩ : ℂ) = (φ₂.symm ⟨z, h₂⟩ : ℂ) := by
    intro z h₁ h₂
    have hzm : z = γ t₁ ∨ z = γ t₂ := by
      obtain ⟨t, ht_mem, rfl⟩ := h₁
      rw [segment_eq_image] at h₂
      obtain ⟨u, -, hu⟩ := h₂
      have him : (γ t).im = y := by
        rw [← hu]
        simp [hy₁, hy₂]
        ring
      by_cases ht1 : t = t₁
      · exact Or.inl (by rw [ht1])
      · by_cases ht2 : t = t₂
        · exact Or.inr (by rw [ht2])
        · exact False.elim ((hgt t ⟨lt_of_le_of_ne ht_mem.1 (Ne.symm ht1),
            lt_of_le_of_ne ht_mem.2 ht2⟩).ne' him)
    have hminus1_u : (-1 : ℂ) ∈ upperSemi := by simp [upperSemi]
    have hminus1_l : (-1 : ℂ) ∈ lowerSemi := by simp [lowerSemi]
    have hone_u : (1 : ℂ) ∈ upperSemi := by simp [upperSemi]
    have hone_l : (1 : ℂ) ∈ lowerSemi := by simp [lowerSemi]
    rcases hzm with rfl | rfl
    · have h1 : φ₁ ⟨-1, hminus1_u⟩ = ⟨γ t₁, h₁⟩ := Subtype.ext (by rw [hφ₁_val]; simp)
      have h2 : φ₂ ⟨-1, hminus1_l⟩ = ⟨γ t₁, h₂⟩ := Subtype.ext (by rw [hφ₂_val]; simp)
      rw [φ₁.symm_apply_eq.mpr h1.symm, φ₂.symm_apply_eq.mpr h2.symm]
    · have h1 : φ₁ ⟨1, hone_u⟩ = ⟨γ t₂, h₁⟩ := Subtype.ext (by rw [hφ₁_val]; simp)
      have h2 : φ₂ ⟨1, hone_l⟩ = ⟨γ t₂, h₂⟩ := Subtype.ext (by rw [hφ₂_val]; simp)
      rw [φ₁.symm_apply_eq.mpr h1.symm, φ₂.symm_apply_eq.mpr h2.symm]
  obtain ⟨φ₀, hφ₀₁, hφ₀₂⟩ := exists_homeomorph_union_of_closed_agree isClosed_upperSemi
    isClosed_lowerSemi hcl₁ hcl₂ φ₁ φ₂ hφ_agree hφ_inv
  let sphCast : ↥(sphere (0 : ℂ) 1) ≃ₜ ↥(upperSemi ∪ lowerSemi) :=
    Homeomorph.setCongr upperSemi_union_lowerSemi.symm
  let φ : ↥(sphere (0 : ℂ) 1) ≃ₜ ↥B := sphCast.trans φ₀
  have he₁_maps : MapsTo e₁ (sphere (0 : ℂ) 1) B := fun u hu =>
    he₁_sph ▸ mem_image_of_mem e₁ hu
  have he₁_bij : Bijective (fun u : ↥(sphere (0 : ℂ) 1) => (⟨e₁ u.1, he₁_maps u.2⟩ : ↥B)) := by
    refine ⟨fun u₁ u₂ h => Subtype.ext (e₁.injective (congrArg Subtype.val h)), fun z => ?_⟩
    have hz : z.1 ∈ e₁ '' sphere 0 1 := he₁_sph.symm ▸ z.2
    obtain ⟨u, hu, hu_eq⟩ := hz
    exact ⟨⟨u, hu⟩, Subtype.ext hu_eq⟩
  let ψ : ↥(sphere (0 : ℂ) 1) ≃ₜ ↥B :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ he₁_bij)
      ((e₁.continuous.comp continuous_subtype_val).subtype_mk _)
  let τ : ↥(sphere (0 : ℂ) 1) ≃ₜ ↥(sphere (0 : ℂ) 1) := φ.trans ψ.symm
  let e : ℂ ≃ₜ ℂ := τ.sphereCone.trans e₁
  refine ⟨e, ?_, ?_, ?_⟩
  · have hcone_cl : τ.sphereCone '' closedBall (0 : ℂ) 1 = closedBall (0 : ℂ) 1 :=
      (τ.bijOn_sphereCone_closedBall 1).image_eq
    change (e₁ ∘ τ.sphereCone) '' closedBall (0 : ℂ) 1 = TauCeti.filledHull B
    rw [image_comp, hcone_cl, he₁_cl]
  · intro u hu hre
    have husph : u ∈ sphere (0 : ℂ) 1 := mem_sphere_zero_iff_norm.mpr hu.1
    have heu : e u = (φ ⟨u, husph⟩ : ℂ) := by
      change e₁ (τ.sphereCone u) = (φ ⟨u, husph⟩ : ℂ)
      have hc : τ.sphereCone u = (τ ⟨u, husph⟩ : ℂ) := τ.sphereCone_apply_coe ⟨u, husph⟩
      rw [hc]
      have hψ : (ψ (τ ⟨u, husph⟩) : ℂ) = (φ ⟨u, husph⟩ : ℂ) := by
        change (ψ (ψ.symm (φ ⟨u, husph⟩)) : ℂ) = (φ ⟨u, husph⟩ : ℂ)
        rw [ψ.apply_symm_apply]
      exact hψ
    rw [heu]
    have hφu : (φ ⟨u, husph⟩ : ℂ) = (φ₁ ⟨u, hu⟩ : ℂ) := hφ₀₁ u hu
    rw [hφu, hφ₁_val]
    have habs := abs_lt.mp hre
    have hs0 : 0 < (u.re + 1) / 2 := by linarith
    have hs1 : (u.re + 1) / 2 < 1 := by linarith
    exact ⟨(1 - (u.re + 1) / 2) * t₁ + (u.re + 1) / 2 * t₂, ⟨by nlinarith, by nlinarith⟩, rfl⟩
  · intro u hu
    have husph : u ∈ sphere (0 : ℂ) 1 := mem_sphere_zero_iff_norm.mpr hu.1
    have heu : e u = (φ ⟨u, husph⟩ : ℂ) := by
      change e₁ (τ.sphereCone u) = (φ ⟨u, husph⟩ : ℂ)
      have hc : τ.sphereCone u = (τ ⟨u, husph⟩ : ℂ) := τ.sphereCone_apply_coe ⟨u, husph⟩
      rw [hc]
      have hψ : (ψ (τ ⟨u, husph⟩) : ℂ) = (φ ⟨u, husph⟩ : ℂ) := by
        change (ψ (ψ.symm (φ ⟨u, husph⟩)) : ℂ) = (φ ⟨u, husph⟩ : ℂ)
        rw [ψ.apply_symm_apply]
      exact hψ
    rw [heu]
    have hφu : (φ ⟨u, husph⟩ : ℂ) = (φ₂ ⟨u, hu⟩ : ℂ) := hφ₀₂ u hu
    rw [hφu]
    exact (φ₂ ⟨u, hu⟩).2

/-! ### 4. Four-Direction Bigon Elimination Theorems -/

/-- **Upper bigon elimination ambient isotopy**: given a closed embedding `γ : ℝ → ℂ` forming an
innermost upper bigon `B = γ([t₁, t₂]) ∪ [γ t₁, γ t₂]` over `{im = y₀}` inside an open set `U`
with local strict crossing tails of length `δ`, there exists an ambient isotopy `Φ` of `ℂ`
supported in `U` that fixes `γ(t)` for all `t ∉ (t₁ - δ, t₂ + δ)` and moves the entire subarc
`γ((t₁ - δ, t₂ + δ))` strictly into `{im < y₀}`. -/
theorem exists_ambientIsotopy_eliminate_upper_bigon
    {γ : ℝ → ℂ} (hγ : IsClosedEmbedding γ)
    {U : Set ℂ} (hU : IsOpen U)
    {t₁ t₂ y₀ δ : ℝ} (ht : t₁ < t₂) (hδ : 0 < δ)
    (hy₁ : (γ t₁).im = y₀) (hy₂ : (γ t₂).im = y₀)
    (harc_gt : ∀ t ∈ Ioo t₁ t₂, y₀ < (γ t).im)
    (hleft_lt : ∀ t ∈ Ico (t₁ - δ) t₁, (γ t).im < y₀)
    (hright_lt : ∀ t ∈ Ioc t₂ (t₂ + δ), (γ t).im < y₀)
    (hB_U : TauCeti.filledHull (γ '' Icc t₁ t₂ ∪ segment ℝ (γ t₁) (γ t₂)) ⊆ U)
    (hB_disj : ∀ t : ℝ, t ∉ Icc t₁ t₂ →
      γ t ∉ TauCeti.filledHull (γ '' Icc t₁ t₂ ∪ segment ℝ (γ t₁) (γ t₂))) :
    ∃ Φ : TauCeti.AmbientIsotopy ℂ,
      (∀ (s : I) (z : ℂ), z ∉ U → Φ.toContinuousMap (s, z) = z) ∧
      (∀ t : ℝ, t ∉ Ioo (t₁ - δ) (t₂ + δ) → Φ.final (γ t) = γ t) ∧
      (∀ t ∈ Ioo (t₁ - δ) (t₂ + δ), (Φ.final (γ t)).im < y₀) := by
  set B : Set ℂ := γ '' Icc t₁ t₂ ∪ segment ℝ (γ t₁) (γ t₂)
  have hB : TauCeti.IsJordanCurve B :=
    isJordanCurve_upperBigon hγ.continuous hγ.injective ht hy₁ hy₂ harc_gt
  obtain ⟨e₀, -, -, he₀_cl⟩ := hB.exists_homeomorph_image_sphere
  let Kout : Set ℂ := Uᶜ ∪ γ '' (Ioo (t₁ - δ) (t₂ + δ))ᶜ
  have hKout_cl : IsClosed Kout :=
    hU.isClosed_compl.union (hγ.isClosedMap _ isOpen_Ioo.isClosed_compl)
  have hB_Kout : Disjoint (TauCeti.filledHull B) Kout := by
    rw [disjoint_left]
    rintro z hz (hzU | ⟨t, ht_out, rfl⟩)
    · exact hzU (hB_U hz)
    · have ht_not : t ∉ Icc t₁ t₂ := fun hm =>
        ht_out ⟨by linarith [hm.1], by linarith [hm.2]⟩
      exact hB_disj t ht_not hz
  have hcl_sub_W0 : closedBall (0 : ℂ) 1 ⊆ e₀ ⁻¹' Koutᶜ := fun w hw => by
    have hmem : e₀ w ∈ TauCeti.filledHull B := he₀_cl ▸ mem_image_of_mem e₀ hw
    exact disjoint_left.mp hB_Kout hmem
  obtain ⟨η₀, hη₀_pos, hη₀⟩ := exists_pos_of_isCompact_subset_isOpen
    (isCompact_closedBall 0 1) (hKout_cl.isOpen_compl.preimage e₀.continuous) hcl_sub_W0
  let r : ℝ := 1 + η₀
  let r' : ℝ := 1 + η₀ / 2
  have hr'_gt : 1 < r' := by dsimp only [r']; linarith
  have hr'_lt : r' < r := by dsimp only [r, r']; linarith
  have he₀_ball_r : e₀ '' ball (0 : ℂ) r ⊆ Koutᶜ := by
    rintro z ⟨w, hw, rfl⟩
    apply hη₀ w
    by_cases hw1 : ‖w‖ ≤ 1
    · exact ⟨w, mem_closedBall_zero_iff.mpr hw1, by simp [hη₀_pos.le]⟩
    · push Not at hw1
      have hwpos : 0 < ‖w‖ := lt_trans zero_lt_one hw1
      let u : ℂ := (‖w‖⁻¹ : ℝ) • w
      have hu : u ∈ closedBall (0 : ℂ) 1 := by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hwpos),
          inv_mul_cancel₀ hwpos.ne']
      have hdist : dist w u ≤ η₀ := by
        rw [dist_eq_norm]
        have hdiff : w - u = (1 - ‖w‖⁻¹ : ℝ) • w := by
          dsimp only [u]; rw [sub_smul, one_smul]
        rw [hdiff, norm_smul, Real.norm_eq_abs]
        have h1pos : 0 < 1 - ‖w‖⁻¹ := by
          have : ‖w‖⁻¹ < 1 := inv_lt_one_of_one_lt₀ hw1
          linarith
        rw [abs_of_pos h1pos, sub_mul, one_mul, inv_mul_cancel₀ hwpos.ne']
        have hwr : ‖w‖ < r := mem_ball_zero_iff.mp hw
        dsimp only [r] at hwr
        linarith
      exact ⟨u, hu, hdist⟩
  have hB_sub_r' : TauCeti.filledHull B ⊆ e₀ '' ball (0 : ℂ) r' := by
    rw [← he₀_cl]
    exact image_mono (closedBall_subset_ball hr'_gt)
  obtain ⟨ρ₀, hρ₀_pos, hρ₀⟩ := exists_pos_of_isCompact_subset_isOpen
    hB.isCompact_filledHull (e₀.isOpenMap _ isOpen_ball) hB_sub_r'
  have hcont₁ := Metric.continuousAt_iff.mp (hγ.continuous.continuousAt (x := t₁)) ρ₀ hρ₀_pos
  have hcont₂ := Metric.continuousAt_iff.mp (hγ.continuous.continuousAt (x := t₂)) ρ₀ hρ₀_pos
  obtain ⟨d₁, hd₁_pos, hd₁⟩ := hcont₁
  obtain ⟨d₂, hd₂_pos, hd₂⟩ := hcont₂
  let δ₁ : ℝ := min δ (min (d₁ / 2) (d₂ / 2))
  have hδ₁_pos : 0 < δ₁ := lt_min hδ (lt_min (half_pos hd₁_pos) (half_pos hd₂_pos))
  have hδ₁_le_δ : δ₁ ≤ δ := min_le_left _ _
  have hγ_tail₁ : ∀ t ∈ Icc (t₁ - δ₁) t₁, dist (γ t) (γ t₁) < ρ₀ := fun t ht_mem => by
    apply hd₁
    rw [Real.dist_eq, abs_lt]
    have hd1 : δ₁ ≤ d₁ / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
    constructor <;> linarith [ht_mem.1, ht_mem.2]
  have hγ_tail₂ : ∀ t ∈ Icc t₂ (t₂ + δ₁), dist (γ t) (γ t₂) < ρ₀ := fun t ht_mem => by
    apply hd₂
    rw [Real.dist_eq, abs_lt]
    have hd2 : δ₁ ≤ d₂ / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
    constructor <;> linarith [ht_mem.1, ht_mem.2]
  have hy_left : (γ (t₁ - δ₁)).im < y₀ :=
    hleft_lt (t₁ - δ₁) ⟨by linarith, by linarith⟩
  have hy_right : (γ (t₂ + δ₁)).im < y₀ :=
    hright_lt (t₂ + δ₁) ⟨by linarith, by linarith⟩
  let y₁ : ℝ := (y₀ + max (γ (t₁ - δ₁)).im (γ (t₂ + δ₁)).im) / 2
  have hy₁_lt : y₁ < y₀ := by
    dsimp only [y₁]
    have hmax : max (γ (t₁ - δ₁)).im (γ (t₂ + δ₁)).im < y₀ := max_lt hy_left hy_right
    linarith
  have hy_left_lt : (γ (t₁ - δ₁)).im < y₁ := by
    dsimp only [y₁]
    have hmax := le_max_left (γ (t₁ - δ₁)).im (γ (t₂ + δ₁)).im
    linarith
  have hy_right_lt : (γ (t₂ + δ₁)).im < y₁ := by
    dsimp only [y₁]
    have hmax := le_max_right (γ (t₁ - δ₁)).im (γ (t₂ + δ₁)).im
    linarith
  have him_cont : Continuous (fun t : ℝ => (γ t).im) := Complex.continuous_im.comp hγ.continuous
  let S₁ : Set ℝ := {t ∈ Icc (t₁ - δ₁) t₁ | (γ t).im = y₁}
  have hS₁_cl : IsClosed S₁ :=
    isClosed_Icc.inter (isClosed_eq him_cont continuous_const)
  have hS₁_ne : S₁.Nonempty := by
    have hmem : y₁ ∈ Icc (γ (t₁ - δ₁)).im (γ t₁).im := ⟨hy_left_lt.le, by linarith⟩
    obtain ⟨t, ht_mem, hteq⟩ :=
      intermediate_value_Icc (by linarith : t₁ - δ₁ ≤ t₁) him_cont.continuousOn hmem
    exact ⟨t, ht_mem, hteq⟩
  have hS₁_bdd : BddAbove S₁ := ⟨t₁, fun t ht_mem => ht_mem.1.2⟩
  let t₁' : ℝ := sSup S₁
  have ht₁'_mem : t₁' ∈ S₁ := hS₁_cl.csSup_mem hS₁_ne hS₁_bdd
  have ht₁'_im : (γ t₁').im = y₁ := ht₁'_mem.2
  have ht₁'_gt : t₁ - δ₁ < t₁' := lt_of_le_of_ne ht₁'_mem.1.1 fun heq => by
    have : (γ (t₁ - δ₁)).im = y₁ := heq ▸ ht₁'_im
    linarith
  have ht₁'_lt : t₁' < t₁ := lt_of_le_of_ne ht₁'_mem.1.2 fun heq => by
    have : (γ t₁).im = y₁ := heq ▸ ht₁'_im
    linarith
  have ht₁'_above : ∀ t ∈ Ioc t₁' t₁, y₁ < (γ t).im := by
    intro t ht_mem
    by_contra hle
    push Not at hle
    have hmem : y₁ ∈ Icc (γ t).im (γ t₁).im := ⟨hle, by linarith⟩
    obtain ⟨s, hs_mem, hseq⟩ :=
      intermediate_value_Icc ht_mem.2 him_cont.continuousOn hmem
    have hsS₁ : s ∈ S₁ := ⟨⟨by linarith [ht₁'_mem.1.1, ht_mem.1, hs_mem.1], hs_mem.2⟩, hseq⟩
    have hle_sup : s ≤ t₁' := le_csSup hS₁_bdd hsS₁
    linarith [ht_mem.1, hs_mem.1]
  let S₂ : Set ℝ := {t ∈ Icc t₂ (t₂ + δ₁) | (γ t).im = y₁}
  have hS₂_cl : IsClosed S₂ :=
    isClosed_Icc.inter (isClosed_eq him_cont continuous_const)
  have hS₂_ne : S₂.Nonempty := by
    have hmem : y₁ ∈ Icc (γ (t₂ + δ₁)).im (γ t₂).im := ⟨hy_right_lt.le, by linarith⟩
    obtain ⟨t, ht_mem, hteq⟩ :=
      intermediate_value_Icc' (by linarith : t₂ ≤ t₂ + δ₁) him_cont.continuousOn hmem
    exact ⟨t, ht_mem, hteq⟩
  have hS₂_bdd : BddBelow S₂ := ⟨t₂, fun t ht_mem => ht_mem.1.1⟩
  let t₂' : ℝ := sInf S₂
  have ht₂'_mem : t₂' ∈ S₂ := hS₂_cl.csInf_mem hS₂_ne hS₂_bdd
  have ht₂'_im : (γ t₂').im = y₁ := ht₂'_mem.2
  have ht₂'_gt : t₂ < t₂' := lt_of_le_of_ne ht₂'_mem.1.1 fun heq => by
    have : (γ t₂).im = y₁ := heq.symm ▸ ht₂'_im
    linarith
  have ht₂'_lt : t₂' < t₂ + δ₁ := lt_of_le_of_ne ht₂'_mem.1.2 fun heq => by
    have : (γ (t₂ + δ₁)).im = y₁ := heq ▸ ht₂'_im
    linarith
  have ht₂'_above : ∀ t ∈ Ico t₂ t₂', y₁ < (γ t).im := by
    intro t ht_mem
    by_contra hle
    push Not at hle
    have hmem : y₁ ∈ Icc (γ t).im (γ t₂).im := ⟨hle, by linarith⟩
    obtain ⟨s, hs_mem, hseq⟩ :=
      intermediate_value_Icc' ht_mem.1 him_cont.continuousOn hmem
    have hsS₂ : s ∈ S₂ := ⟨⟨hs_mem.1, by linarith [ht₂'_mem.1.2, ht_mem.2, hs_mem.2]⟩, hseq⟩
    have hinf_le : t₂' ≤ s := csInf_le hS₂_bdd hsS₂
    linarith [ht_mem.2, hs_mem.2]
  have ht'_lt : t₁' < t₂' := by linarith
  have harc'_gt : ∀ t ∈ Ioo t₁' t₂', y₁ < (γ t).im := fun t ht_mem => by
    by_cases h1 : t ≤ t₁
    · exact ht₁'_above t ⟨ht_mem.1, h1⟩
    · by_cases h2 : t < t₂
      · exact lt_trans hy₁_lt (harc_gt t ⟨by linarith, h2⟩)
      · exact ht₂'_above t ⟨by linarith, ht_mem.2⟩
  set B' : Set ℂ := γ '' Icc t₁' t₂' ∪ segment ℝ (γ t₁') (γ t₂')
  have hB'_sub_r' : B' ⊆ e₀ '' ball (0 : ℂ) r' := by
    rintro z (⟨t, ht_mem, rfl⟩ | hz_seg)
    · by_cases h1 : t ≤ t₁
      · apply hρ₀
        refine ⟨γ t₁, TauCeti.subset_filledHull (Or.inl ⟨t₁, left_mem_Icc.mpr ht.le, rfl⟩), ?_⟩
        exact (hγ_tail₁ t ⟨by linarith [ht₁'_mem.1.1, ht_mem.1], h1⟩).le
      · by_cases h2 : t ≤ t₂
        · exact hB_sub_r' (TauCeti.subset_filledHull (Or.inl ⟨t, ⟨by linarith, h2⟩, rfl⟩))
        · apply hρ₀
          refine ⟨γ t₂, TauCeti.subset_filledHull (Or.inl ⟨t₂, right_mem_Icc.mpr ht.le, rfl⟩), ?_⟩
          exact (hγ_tail₂ t ⟨by linarith, by linarith [ht₂'_mem.1.2, ht_mem.2]⟩).le
    · rw [segment_eq_image] at hz_seg
      obtain ⟨s, ⟨hs0, hs1⟩, rfl⟩ := hz_seg
      apply hρ₀
      refine ⟨(1 - s) • γ t₁ + s • γ t₂,
        TauCeti.subset_filledHull (Or.inr (by rw [segment_eq_image]; exact ⟨s, ⟨hs0, hs1⟩, rfl⟩)),
        ?_⟩
      have hd₁' : ‖γ t₁' - γ t₁‖ < ρ₀ := by
        simpa [dist_eq_norm] using hγ_tail₁ t₁' ht₁'_mem.1
      have hd₂' : ‖γ t₂' - γ t₂‖ < ρ₀ := by
        simpa [dist_eq_norm] using hγ_tail₂ t₂' ht₂'_mem.1
      rw [dist_eq_norm]
      have hdiff : ((1 - s) • γ t₁' + s • γ t₂') - ((1 - s) • γ t₁ + s • γ t₂) =
          (1 - s) • (γ t₁' - γ t₁) + s • (γ t₂' - γ t₂) := by module
      rw [hdiff]
      calc ‖(1 - s) • (γ t₁' - γ t₁) + s • (γ t₂' - γ t₂)‖
          ≤ ‖(1 - s) • (γ t₁' - γ t₁)‖ + ‖s • (γ t₂' - γ t₂)‖ := norm_add_le _ _
        _ = (1 - s) * ‖γ t₁' - γ t₁‖ + s * ‖γ t₂' - γ t₂‖ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
              abs_of_nonneg (by linarith), abs_of_nonneg hs0]
        _ ≤ (1 - s) * ρ₀ + s * ρ₀ := by nlinarith
        _ = ρ₀ := by ring
  have hfilledB'_sub : TauCeti.filledHull B' ⊆ e₀ '' ball (0 : ℂ) r := by
    have hcl_sub : B' ⊆ TauCeti.filledHull (e₀ '' sphere (0 : ℂ) r') := by
      rw [← TauCeti.image_filledHull_homeomorph, TauCeti.filledHull_sphere 0 (by positivity)]
      exact hB'_sub_r'.trans (image_mono ball_subset_closedBall)
    have h1 : TauCeti.filledHull B' ⊆ e₀ '' closedBall (0 : ℂ) r' := by
      have hsub := TauCeti.subset_filledHull_iff.mp hcl_sub
      rwa [← TauCeti.image_filledHull_homeomorph,
        TauCeti.filledHull_sphere 0 (by positivity)] at hsub
    exact h1.trans (image_mono (closedBall_subset_ball hr'_lt))
  obtain ⟨e, he_cl, he_up, he_lo⟩ := exists_normalized_schoenflies_upperBigon
    hγ.continuous hγ.injective ht'_lt ht₁'_im ht₂'_im harc'_gt
  have hlo_sub : lowerSemi ⊆ e ⁻¹' {z : ℂ | z.im < y₀} := by
    intro u hu
    have hseg := he_lo u hu
    rw [segment_eq_image] at hseg
    obtain ⟨s, -, hs⟩ := hseg
    change (e u).im < y₀
    rw [← hs]
    have him : ((1 - s) • γ t₁' + s • γ t₂').im = y₁ := by
      simp [ht₁'_im, ht₂'_im]
      ring
    linarith
  have hlo_comp : IsCompact lowerSemi :=
    (isCompact_sphere (0 : ℂ) 1).of_isClosed_subset isClosed_lowerSemi
      (fun u hu => mem_sphere_zero_iff_norm.mpr hu.1)
  have hW_lo_open : IsOpen (e ⁻¹' {z : ℂ | z.im < y₀}) :=
    (isOpen_lt Complex.continuous_im continuous_const).preimage e.continuous
  obtain ⟨ε₀, hε₀_pos, hε₀⟩ := exists_pos_of_isCompact_subset_isOpen hlo_comp hW_lo_open hlo_sub
  let ε : ℝ := min ε₀ (1 / 2)
  have hε_pos : 0 < ε := lt_min hε₀_pos (by norm_num)
  have hε_le : ε ≤ ε₀ := min_le_left _ _
  have hε_half : ε ≤ 1 / 2 := min_le_right _ _
  let x₀ : ℝ := 1 - ε ^ 2 / 4
  let x₁ : ℝ := (x₀ + 1) / 2
  have hε_sq_pos : 0 < ε ^ 2 := sq_pos_of_pos hε_pos
  have hε_sq_le : ε ^ 2 ≤ 1 / 4 := by
    calc ε ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := sq_le_sq' (by linarith) hε_half
      _ = 1 / 4 := by norm_num
  have hx₀_pos : 0 < x₀ := by dsimp only [x₀]; linarith
  have hx₀_lt : x₀ < 1 := by dsimp only [x₀]; linarith
  have hx₀₁ : x₀ < x₁ := by dsimp only [x₁]; linarith
  have hx₁_lt : x₁ < 1 := by dsimp only [x₁]; linarith
  have hx₁_pos : 0 < x₁ := lt_trans hx₀_pos hx₀₁
  have h1x₁_pos : 0 < 1 - x₁ ^ 2 := by
    have hsq : x₁ ^ 2 < 1 ^ 2 := sq_lt_sq' (by linarith) hx₁_lt
    linarith
  let η : ℝ := min (ε / 2) (Real.sqrt (1 - x₁ ^ 2))
  have hη_pos : 0 < η := lt_min (half_pos hε_pos) (Real.sqrt_pos.mpr h1x₁_pos)
  have hη_lt : η < 2 * Real.sqrt (1 - x₁ ^ 2) := by
    have h1 : η ≤ Real.sqrt (1 - x₁ ^ 2) := min_le_right _ _
    linarith [Real.sqrt_pos.mpr h1x₁_pos]
  let Ktails : Set ℂ := γ '' Icc (t₁ - δ) t₁' ∪ γ '' Icc t₂' (t₂ + δ)
  have hKtails_cl : IsClosed Ktails :=
    ((isCompact_Icc.image hγ.continuous).isClosed).union
      ((isCompact_Icc.image hγ.continuous).isClosed)
  let Uarc : Set ℂ := {u : ℂ | u ∈ upperSemi ∧ |u.re| ≤ x₁}
  have hUarc_cl : IsClosed Uarc :=
    isClosed_upperSemi.inter
      (isClosed_le (continuous_abs.comp Complex.continuous_re) continuous_const)
  have hUarc_comp : IsCompact Uarc :=
    (isCompact_sphere (0 : ℂ) 1).of_isClosed_subset hUarc_cl
      (fun u hu => mem_sphere_zero_iff_norm.mpr hu.1.1)
  let W_top : Set ℂ := e ⁻¹' ((e₀ '' ball (0 : ℂ) r) ∩ Ktailsᶜ)
  have hW_top_open : IsOpen W_top :=
    ((e₀.isOpenMap _ isOpen_ball).inter hKtails_cl.isOpen_compl).preimage e.continuous
  have hUarc_sub : Uarc ⊆ W_top := by
    intro u hu
    refine ⟨?_, ?_⟩
    · apply hfilledB'_sub
      rw [← he_cl]
      exact mem_image_of_mem e (mem_closedBall_zero_iff.mpr hu.1.1.le)
    · have heu_oo : e u ∈ γ '' Ioo t₁' t₂' := he_up u hu.1 (lt_of_le_of_lt hu.2 hx₁_lt)
      obtain ⟨t, ht_oo, hteq⟩ := heu_oo
      rintro (⟨s, hs, hseq⟩ | ⟨s, hs, hseq⟩)
      · have : s = t := hγ.injective (hseq.trans hteq.symm)
        linarith [hs.2, ht_oo.1]
      · have : s = t := hγ.injective (hseq.trans hteq.symm)
        linarith [hs.1, ht_oo.2]
  obtain ⟨ρ, hρ_pos, hρ⟩ := exists_pos_of_isCompact_subset_isOpen hUarc_comp hW_top_open hUarc_sub
  obtain ⟨Ψ, hΨ_supp, hΨ_final⟩ :=
    exists_discShearIsotopy hx₀_pos hx₀₁ hx₁_lt hη_pos hη_lt hρ_pos
  have hsupp_out : ∀ w ∈ discShearSupport x₁ ρ,
      w ∉ closedBall (0 : ℂ) 1 → e w ∈ e₀ '' ball (0 : ℂ) r ∧ e w ∉ Ktails := by
    intro w hw hcl
    have hnorm_gt : 1 < ‖w‖ := by simpa [mem_closedBall_zero_iff, not_le] using hcl
    have hsq_gt : 1 < w.re ^ 2 + w.im ^ 2 := by
      have h1 : 1 ^ 2 < ‖w‖ ^ 2 := sq_lt_sq' (by linarith [norm_nonneg w]) hnorm_gt
      rw [one_pow, Complex.sq_norm, Complex.normSq_apply] at h1
      linarith [sq w.re, sq w.im]
    have hrad : 0 ≤ 1 - w.re ^ 2 := by
      have hsq_le : w.re ^ 2 ≤ x₁ ^ 2 := by
        rw [← sq_abs w.re]
        exact sq_le_sq' (by linarith [abs_nonneg w.re]) hw.1
      linarith
    have him_gt : Real.sqrt (1 - w.re ^ 2) < w.im := by
      by_contra hle
      push Not at hle
      have him_abs : |w.im| ≤ Real.sqrt (1 - w.re ^ 2) := abs_le.mpr ⟨hw.2.1, hle⟩
      have hsq_le : w.im ^ 2 ≤ (Real.sqrt (1 - w.re ^ 2)) ^ 2 := by
        rw [← sq_abs w.im]
        exact sq_le_sq' (by linarith [abs_nonneg w.im, Real.sqrt_nonneg (1 - w.re ^ 2)]) him_abs
      rw [Real.sq_sqrt hrad] at hsq_le
      linarith
    let u : ℂ := (w.re : ℂ) + (Real.sqrt (1 - w.re ^ 2) : ℂ) * Complex.I
    have hu_mem : u ∈ Uarc := by
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · have hns : Complex.normSq u = 1 := by
          rw [Complex.normSq_apply]
          simp only [u, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
            mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero,
            Complex.add_im, Complex.mul_im, zero_add]
          have hsq := Real.mul_self_sqrt hrad
          linarith [sq w.re]
        rw [Complex.norm_def, hns, Real.sqrt_one]
      · simp [u, Real.sqrt_nonneg]
      · simp [u, hw.1]
    have hdist : dist w u ≤ ρ := by
      rw [dist_eq_norm]
      have hdiff : w - u = ((w.im - Real.sqrt (1 - w.re ^ 2) : ℝ) : ℂ) * Complex.I := by
        apply Complex.ext <;> simp [u]
      rw [hdiff, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by linarith)]
      linarith [hw.2.2]
    exact hρ w ⟨u, hu_mem, hdist⟩
  have hsupp_sub_r : e '' discShearSupport x₁ ρ ⊆ e₀ '' ball (0 : ℂ) r := by
    rintro z ⟨w, hw, rfl⟩
    by_cases hcl : w ∈ closedBall (0 : ℂ) 1
    · exact hfilledB'_sub (he_cl ▸ mem_image_of_mem e hcl)
    · exact (hsupp_out w hw hcl).1
  have hpush_ball : ∀ w ∈ closedBall (0 : ℂ) 1, (e (Ψ.final w)).im < y₀ := by
    intro w hw
    obtain ⟨hmem_cl, hcase⟩ := hΨ_final w hw
    set v := Ψ.final w
    have hv_norm : v.re ^ 2 + v.im ^ 2 ≤ 1 := by
      have h1 : ‖v‖ ≤ 1 := mem_closedBall_zero_iff.mp hmem_cl
      have h2 : ‖v‖ ^ 2 ≤ 1 ^ 2 := sq_le_sq' (by linarith [norm_nonneg v]) h1
      rw [one_pow, Complex.sq_norm, Complex.normSq_apply] at h2
      linarith [sq v.re, sq v.im]
    apply hε₀ v
    rcases hcase with hside | hlow
    · rcases le_or_gt 0 v.re with hpos | hneg
      · have hvre : x₀ ≤ v.re := by rwa [abs_of_nonneg hpos] at hside
        refine ⟨1, by simp [lowerSemi], ?_⟩
        rw [dist_eq_norm]
        have hsq : ‖v - 1‖ ^ 2 ≤ ε ^ 2 := by
          have h1 : ‖v - 1‖ ^ 2 = (v.re - 1) ^ 2 + v.im ^ 2 := by
            rw [Complex.sq_norm, Complex.normSq_apply]
            simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero]
            ring
          have h2 : (v.re - 1) ^ 2 + v.im ^ 2 = (v.re ^ 2 + v.im ^ 2) + 1 - 2 * v.re := by ring
          rw [h1, h2]
          dsimp only [x₀] at hvre
          linarith
        have hle_ε : ‖v - 1‖ ≤ ε := by
          rw [← Real.sqrt_sq (norm_nonneg (v - 1)), ← Real.sqrt_sq hε_pos.le]
          exact Real.sqrt_le_sqrt hsq
        exact le_trans hle_ε hε_le
      · have hvre : v.re ≤ -x₀ := by
          rw [abs_of_neg hneg] at hside
          linarith
        refine ⟨-1, by simp [lowerSemi], ?_⟩
        rw [dist_eq_norm]
        have hsq : ‖v - (-1)‖ ^ 2 ≤ ε ^ 2 := by
          have h1 : ‖v - (-1)‖ ^ 2 = (v.re + 1) ^ 2 + v.im ^ 2 := by
            rw [Complex.sq_norm, Complex.normSq_apply]
            simp only [sub_neg_eq_add, Complex.add_re, Complex.one_re,
              Complex.add_im, Complex.one_im, add_zero]
            ring
          have h2 : (v.re + 1) ^ 2 + v.im ^ 2 = (v.re ^ 2 + v.im ^ 2) + 1 + 2 * v.re := by ring
          rw [h1, h2]
          dsimp only [x₀] at hvre
          linarith
        have hle_ε : ‖v - (-1)‖ ≤ ε := by
          rw [← Real.sqrt_sq (norm_nonneg (v - (-1))), ← Real.sqrt_sq hε_pos.le]
          exact Real.sqrt_le_sqrt hsq
        exact le_trans hle_ε hε_le
    · have hrad : 0 ≤ 1 - v.re ^ 2 := by linarith [sq_nonneg v.im]
      let u : ℂ := (v.re : ℂ) + ((-Real.sqrt (1 - v.re ^ 2) : ℝ) : ℂ) * Complex.I
      have hu_lo : u ∈ lowerSemi := by
        refine ⟨?_, by simp [u, Real.sqrt_nonneg]⟩
        have hns : Complex.normSq u = 1 := by
          rw [Complex.normSq_apply]
          simp only [u, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
            mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero,
            Complex.add_im, Complex.mul_im, zero_add]
          have hsq := Real.mul_self_sqrt hrad
          linarith [sq v.re]
        rw [Complex.norm_def, hns, Real.sqrt_one]
      have hvim_ge : -Real.sqrt (1 - v.re ^ 2) ≤ v.im := by
        have hsq : v.im ^ 2 ≤ (Real.sqrt (1 - v.re ^ 2)) ^ 2 := by
          rw [Real.sq_sqrt hrad]; linarith
        have habs : |v.im| ≤ Real.sqrt (1 - v.re ^ 2) := by
          rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (Real.sqrt_nonneg (1 - v.re ^ 2))]
          exact Real.sqrt_le_sqrt hsq
        exact (abs_le.mp habs).1
      refine ⟨u, hu_lo, ?_⟩
      rw [dist_eq_norm]
      have hdiff : v - u = ((v.im + Real.sqrt (1 - v.re ^ 2) : ℝ) : ℂ) * Complex.I := by
        apply Complex.ext <;> simp [u]
      rw [hdiff, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by linarith)]
      have hη_le : η ≤ ε / 2 := min_le_left _ _
      linarith
  let Φ : TauCeti.AmbientIsotopy ℂ := Ψ.transport e
  refine ⟨Φ, ?_, ?_, ?_⟩
  · intro s z hzU
    have hnot : e.symm z ∉ discShearSupport x₁ ρ := fun hmem => by
      have hz_r : z ∈ e₀ '' ball (0 : ℂ) r := by
        have := hsupp_sub_r (mem_image_of_mem e hmem)
        simpa using this
      exact (he₀_ball_r hz_r) (Or.inl hzU)
    rw [TauCeti.AmbientIsotopy.transport_apply]
    rw [hΨ_supp s (e.symm z) hnot, e.apply_symm_apply]
  · intro t ht_out
    have hnot : e.symm (γ t) ∉ discShearSupport x₁ ρ := fun hmem => by
      have hz_r : γ t ∈ e₀ '' ball (0 : ℂ) r := by
        have := hsupp_sub_r (mem_image_of_mem e hmem)
        simpa using this
      exact (he₀_ball_r hz_r) (Or.inr ⟨t, ht_out, rfl⟩)
    rw [TauCeti.AmbientIsotopy.final_transport, TauCeti.AmbientIsotopy.final_apply,
      hΨ_supp 1 (e.symm (γ t)) hnot, e.apply_symm_apply]
  · intro t ht_oo
    rw [TauCeti.AmbientIsotopy.final_transport]
    by_cases hcl : e.symm (γ t) ∈ closedBall (0 : ℂ) 1
    · exact hpush_ball (e.symm (γ t)) hcl
    · have htail : t ∈ Icc (t₁ - δ) t₁' ∨ t ∈ Icc t₂' (t₂ + δ) := by
        by_contra hnot
        push Not at hnot
        have hmem_mid : t ∈ Icc t₁' t₂' := by
          constructor
          · by_contra hlt; push Not at hlt
            exact hnot.1 ⟨ht_oo.1.le, hlt.le⟩
          · by_contra hlt; push Not at hlt
            exact hnot.2 ⟨hlt.le, ht_oo.2.le⟩
        have hγ_B' : γ t ∈ TauCeti.filledHull B' :=
          TauCeti.subset_filledHull (Or.inl ⟨t, hmem_mid, rfl⟩)
        rw [← he_cl] at hγ_B'
        obtain ⟨w, hw, hweq⟩ := hγ_B'
        exact hcl (by rwa [← hweq, e.symm_apply_apply])
      have hnot_supp : e.symm (γ t) ∉ discShearSupport x₁ ρ := fun hmem => by
        have hnt := (hsupp_out (e.symm (γ t)) hmem hcl).2
        rw [e.apply_symm_apply] at hnt
        rcases htail with h1 | h2
        · exact hnt (Or.inl ⟨t, h1, rfl⟩)
        · exact hnt (Or.inr ⟨t, h2, rfl⟩)
      rw [TauCeti.AmbientIsotopy.final_apply, hΨ_supp 1 (e.symm (γ t)) hnot_supp,
        e.apply_symm_apply]
      rcases htail with h1 | h2
      · exact hleft_lt t ⟨h1.1, lt_of_le_of_lt h1.2 ht₁'_lt⟩
      · exact hright_lt t ⟨lt_of_lt_of_le ht₂'_gt h2.1, h2.2⟩

private lemma image_segment_of_mul_unit (c : ℂ) (p q : ℂ) :
    (fun z : ℂ => c * z) '' segment ℝ p q = segment ℝ (c * p) (c * q) := by
  rw [segment_eq_image, segment_eq_image, ← image_comp]
  congr 1
  ext s
  simp only [Function.comp_apply, Complex.real_smul]
  ring

private lemma exists_ambientIsotopy_eliminate_rotated_bigon (c : ℂ) (hc : c ≠ 0)
    {γ : ℝ → ℂ} (hγ : IsClosedEmbedding γ)
    {U : Set ℂ} (hU : IsOpen U)
    {t₁ t₂ y₀ δ : ℝ} (ht : t₁ < t₂) (hδ : 0 < δ)
    (hy₁ : (c * γ t₁).im = y₀) (hy₂ : (c * γ t₂).im = y₀)
    (harc_gt : ∀ t ∈ Ioo t₁ t₂, y₀ < (c * γ t).im)
    (hleft_lt : ∀ t ∈ Ico (t₁ - δ) t₁, (c * γ t).im < y₀)
    (hright_lt : ∀ t ∈ Ioc t₂ (t₂ + δ), (c * γ t).im < y₀)
    (hB_U : TauCeti.filledHull (γ '' Icc t₁ t₂ ∪ segment ℝ (γ t₁) (γ t₂)) ⊆ U)
    (hB_disj : ∀ t : ℝ, t ∉ Icc t₁ t₂ →
      γ t ∉ TauCeti.filledHull (γ '' Icc t₁ t₂ ∪ segment ℝ (γ t₁) (γ t₂))) :
    ∃ Φ : TauCeti.AmbientIsotopy ℂ,
      (∀ (s : I) (z : ℂ), z ∉ U → Φ.toContinuousMap (s, z) = z) ∧
      (∀ t : ℝ, t ∉ Ioo (t₁ - δ) (t₂ + δ) → Φ.final (γ t) = γ t) ∧
      (∀ t ∈ Ioo (t₁ - δ) (t₂ + δ), (c * Φ.final (γ t)).im < y₀) := by
  let R : ℂ ≃ₜ ℂ :=
    { toFun := fun z => c * z
      invFun := fun z => c⁻¹ * z
      left_inv := fun z => by simp [inv_mul_cancel_left₀ hc]
      right_inv := fun z => by simp [mul_inv_cancel_left₀ hc]
      continuous_toFun := continuous_const.mul continuous_id
      continuous_invFun := continuous_const.mul continuous_id }
  have hR_B : (R ∘ γ) '' Icc t₁ t₂ ∪ segment ℝ ((R ∘ γ) t₁) ((R ∘ γ) t₂) =
      R '' (γ '' Icc t₁ t₂ ∪ segment ℝ (γ t₁) (γ t₂)) := by
    rw [image_union, ← image_comp]
    congr 1
    exact (image_segment_of_mul_unit c (γ t₁) (γ t₂)).symm
  have hR_filled :
      TauCeti.filledHull ((R ∘ γ) '' Icc t₁ t₂ ∪ segment ℝ ((R ∘ γ) t₁) ((R ∘ γ) t₂)) =
        R '' TauCeti.filledHull (γ '' Icc t₁ t₂ ∪ segment ℝ (γ t₁) (γ t₂)) := by
    rw [hR_B, TauCeti.image_filledHull_homeomorph]
  obtain ⟨Φ₀, hΦ₀_supp, hΦ₀_fix, hΦ₀_lt⟩ := exists_ambientIsotopy_eliminate_upper_bigon
    (R.isClosedEmbedding.comp hγ) (R.isOpenMap _ hU) ht hδ hy₁ hy₂ harc_gt hleft_lt hright_lt
    (by rw [hR_filled]; exact image_mono hB_U)
    (fun t ht_not hmem => by
      rw [hR_filled] at hmem
      exact hB_disj t ht_not (R.injective.mem_set_image.mp hmem))
  let Φ : TauCeti.AmbientIsotopy ℂ := Φ₀.transport R.symm
  refine ⟨Φ, ?_, ?_, ?_⟩
  · intro s z hzU
    rw [TauCeti.AmbientIsotopy.transport_apply]
    have hnot : R z ∉ R '' U := fun h => hzU (R.injective.mem_set_image.mp h)
    have hsymm : R.symm.symm z = R z := rfl
    rw [hsymm, hΦ₀_supp s (R z) hnot, R.symm_apply_apply]
  · intro t ht_out
    rw [TauCeti.AmbientIsotopy.final_transport]
    change R.symm (Φ₀.final ((R ∘ γ) t)) = γ t
    rw [hΦ₀_fix t ht_out]
    exact R.symm_apply_apply (γ t)
  · intro t ht_oo
    rw [TauCeti.AmbientIsotopy.final_transport]
    have heq : c * R.symm (Φ₀.final (R.symm.symm (γ t))) = Φ₀.final ((R ∘ γ) t) :=
      R.apply_symm_apply _
    rw [heq]
    exact hΦ₀_lt t ht_oo

/-- **Lower bigon elimination ambient isotopy**: pushes an innermost lower bigon below `{im = y₀}`
strictly into `{im > y₀}`. -/
theorem exists_ambientIsotopy_eliminate_lower_bigon
    {γ : ℝ → ℂ} (hγ : IsClosedEmbedding γ)
    {U : Set ℂ} (hU : IsOpen U)
    {t₁ t₂ y₀ δ : ℝ} (ht : t₁ < t₂) (hδ : 0 < δ)
    (hy₁ : (γ t₁).im = y₀) (hy₂ : (γ t₂).im = y₀)
    (harc_lt : ∀ t ∈ Ioo t₁ t₂, (γ t).im < y₀)
    (hleft_gt : ∀ t ∈ Ico (t₁ - δ) t₁, y₀ < (γ t).im)
    (hright_gt : ∀ t ∈ Ioc t₂ (t₂ + δ), y₀ < (γ t).im)
    (hB_U : TauCeti.filledHull (γ '' Icc t₁ t₂ ∪ segment ℝ (γ t₁) (γ t₂)) ⊆ U)
    (hB_disj : ∀ t : ℝ, t ∉ Icc t₁ t₂ →
      γ t ∉ TauCeti.filledHull (γ '' Icc t₁ t₂ ∪ segment ℝ (γ t₁) (γ t₂))) :
    ∃ Φ : TauCeti.AmbientIsotopy ℂ,
      (∀ (s : I) (z : ℂ), z ∉ U → Φ.toContinuousMap (s, z) = z) ∧
      (∀ t : ℝ, t ∉ Ioo (t₁ - δ) (t₂ + δ) → Φ.final (γ t) = γ t) ∧
      (∀ t ∈ Ioo (t₁ - δ) (t₂ + δ), y₀ < (Φ.final (γ t)).im) := by
  obtain ⟨Φ, hsupp, hfix, hlt⟩ := exists_ambientIsotopy_eliminate_rotated_bigon (-1 : ℂ)
    (by norm_num) hγ hU (y₀ := -y₀) ht hδ (by simp [hy₁]) (by simp [hy₂])
    (fun t ht_mem => by simpa using harc_lt t ht_mem)
    (fun t ht_mem => by simpa using hleft_gt t ht_mem)
    (fun t ht_mem => by simpa using hright_gt t ht_mem)
    hB_U hB_disj
  exact ⟨Φ, hsupp, hfix, fun t ht_mem => by simpa using hlt t ht_mem⟩

/-- **Right bigon elimination ambient isotopy**: pushes an innermost right bigon to the right of
`{re = x₀}` strictly into `{re < x₀}`. -/
theorem exists_ambientIsotopy_eliminate_right_bigon
    {γ : ℝ → ℂ} (hγ : IsClosedEmbedding γ)
    {U : Set ℂ} (hU : IsOpen U)
    {t₁ t₂ x₀ δ : ℝ} (ht : t₁ < t₂) (hδ : 0 < δ)
    (hx₁ : (γ t₁).re = x₀) (hx₂ : (γ t₂).re = x₀)
    (harc_gt : ∀ t ∈ Ioo t₁ t₂, x₀ < (γ t).re)
    (hleft_lt : ∀ t ∈ Ico (t₁ - δ) t₁, (γ t).re < x₀)
    (hright_lt : ∀ t ∈ Ioc t₂ (t₂ + δ), (γ t).re < x₀)
    (hB_U : TauCeti.filledHull (γ '' Icc t₁ t₂ ∪ segment ℝ (γ t₁) (γ t₂)) ⊆ U)
    (hB_disj : ∀ t : ℝ, t ∉ Icc t₁ t₂ →
      γ t ∉ TauCeti.filledHull (γ '' Icc t₁ t₂ ∪ segment ℝ (γ t₁) (γ t₂))) :
    ∃ Φ : TauCeti.AmbientIsotopy ℂ,
      (∀ (s : I) (z : ℂ), z ∉ U → Φ.toContinuousMap (s, z) = z) ∧
      (∀ t : ℝ, t ∉ Ioo (t₁ - δ) (t₂ + δ) → Φ.final (γ t) = γ t) ∧
      (∀ t ∈ Ioo (t₁ - δ) (t₂ + δ), (Φ.final (γ t)).re < x₀) := by
  obtain ⟨Φ, hsupp, hfix, hlt⟩ := exists_ambientIsotopy_eliminate_rotated_bigon Complex.I
    Complex.I_ne_zero hγ hU (y₀ := x₀) ht hδ (by simp [hx₁]) (by simp [hx₂])
    (fun t ht_mem => by simpa using harc_gt t ht_mem)
    (fun t ht_mem => by simpa using hleft_lt t ht_mem)
    (fun t ht_mem => by simpa using hright_lt t ht_mem)
    hB_U hB_disj
  exact ⟨Φ, hsupp, hfix, fun t ht_mem => by simpa using hlt t ht_mem⟩

/-- **Left bigon elimination ambient isotopy**: pushes an innermost left bigon to the left of
`{re = x₀}` strictly into `{re > x₀}`. -/
theorem exists_ambientIsotopy_eliminate_left_bigon
    {γ : ℝ → ℂ} (hγ : IsClosedEmbedding γ)
    {U : Set ℂ} (hU : IsOpen U)
    {t₁ t₂ x₀ δ : ℝ} (ht : t₁ < t₂) (hδ : 0 < δ)
    (hx₁ : (γ t₁).re = x₀) (hx₂ : (γ t₂).re = x₀)
    (harc_lt : ∀ t ∈ Ioo t₁ t₂, (γ t).re < x₀)
    (hleft_gt : ∀ t ∈ Ico (t₁ - δ) t₁, x₀ < (γ t).re)
    (hright_gt : ∀ t ∈ Ioc t₂ (t₂ + δ), x₀ < (γ t).re)
    (hB_U : TauCeti.filledHull (γ '' Icc t₁ t₂ ∪ segment ℝ (γ t₁) (γ t₂)) ⊆ U)
    (hB_disj : ∀ t : ℝ, t ∉ Icc t₁ t₂ →
      γ t ∉ TauCeti.filledHull (γ '' Icc t₁ t₂ ∪ segment ℝ (γ t₁) (γ t₂))) :
    ∃ Φ : TauCeti.AmbientIsotopy ℂ,
      (∀ (s : I) (z : ℂ), z ∉ U → Φ.toContinuousMap (s, z) = z) ∧
      (∀ t : ℝ, t ∉ Ioo (t₁ - δ) (t₂ + δ) → Φ.final (γ t) = γ t) ∧
      (∀ t ∈ Ioo (t₁ - δ) (t₂ + δ), x₀ < (Φ.final (γ t)).re) := by
  obtain ⟨Φ, hsupp, hfix, hlt⟩ := exists_ambientIsotopy_eliminate_rotated_bigon (-Complex.I)
    (neg_ne_zero.mpr Complex.I_ne_zero) hγ hU (y₀ := -x₀) ht hδ (by simp [hx₁]) (by simp [hx₂])
    (fun t ht_mem => by simpa using harc_lt t ht_mem)
    (fun t ht_mem => by simpa using hleft_gt t ht_mem)
    (fun t ht_mem => by simpa using hright_gt t ht_mem)
    hB_U hB_disj
  exact ⟨Φ, hsupp, hfix, fun t ht_mem => by simpa using hlt t ht_mem⟩

end LowComplexityTorus

end
