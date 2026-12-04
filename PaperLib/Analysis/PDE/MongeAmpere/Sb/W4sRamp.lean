/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.PDE.MongeAmpere.Sb.PartialRegularity
public import PaperLib.Analysis.PDE.MongeAmpere.Sb.SobolevApprox
public import PaperLib.Analysis.PDE.MongeAmpere.Sb.SobolevMorrey

import PaperLib.Analysis.ConvexPolyhedronSobolev.ConvexLipschitzDomain
import PaperLib.Analysis.EllipticBoundarySystems.DomainRegularity
import PaperLib.Analysis.EllipticBoundarySystems.SobolevEmbeddingTools
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Topology.MetricSpace.Holder
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.Analysis.Sobolev.LipschitzDomain.Morrey
import TauCeti.Analysis.Sobolev.LipschitzDomain.Wkp.Morrey
import TauCeti.Analysis.Sobolev.WeakDeriv.Bilinear.Holder
import TauCeti.Analysis.Sobolev.WeakDeriv.ChainRule
import TauCeti.Analysis.Sobolev.Wkp.Classical

/-!
# Smooth Clamping Ramp, `W^{2,s}` Composition, and `C^{1,α}` Morrey Gradient Bounds

Provides the standard Lean axioms analytic ramp tools needed for the `W^{4,s}(Ω)` (`s > n`)
Leray–Schauder
continuation proof:

1. Smooth `C^∞` clamping ramp `smoothClamp a b : ℝ → ℝ` equal to `id` on `[a, b]` with range
   `[a / 2, 2 * b]` and global `C³` bounds (`exists_smoothClamp_c3_bounds`).
2. Supercritical `W^{2,s}(Ω)` (`s > n`) composition `compWkp` with globally `C³`-bounded smooth
   maps, with quadratic growth and local Lipschitz continuity (`exists_wkp2_comp_smooth_sb`).
3. Morrey `C^{1,αM}` gradient Hölder bounds (`exists_wkp2_gradMorrey_holder_sb`) and uniform
   `LocalCkHolder 1 αM` bounds for smooth positive reciprocals (`exists_inv_localCkHolder_sb`).
-/

public section

noncomputable section

open Bornology Filter InnerProductSpace MeasureTheory Metric Set TopologicalSpace Topology
open scoped ContDiff Distributions ENNReal Gradient NNReal RealInnerProductSpace

namespace TauCeti.PDE

/-! ## Section 1: Smooth Clamping Ramp `smoothClamp` -/

section SmoothClamp

/-- Smoothly clamp `y : ℝ` from below at `a` using a transition on `[a / 2, a]`. -/
private def smoothClampLeft (a y : ℝ) : ℝ :=
  let τ := Real.smoothTransition ((y - a / 2) / (a / 2))
  a * (1 - τ) + y * τ

/-- Smoothly clamp `z : ℝ` from above at `b` using a transition on `[b, 2 * b]`. -/
private def smoothClampRight (b z : ℝ) : ℝ :=
  let τ := Real.smoothTransition ((z - b) / b)
  z * (1 - τ) + b * τ

/-- Smooth `C^∞` clamping map on `ℝ`: equals `id` on `[a, b]` and maps `ℝ` into
`[a / 2, 2 * b]`. -/
def smoothClamp (a b y : ℝ) : ℝ :=
  smoothClampRight b (smoothClampLeft a y)

theorem contDiff_smoothClamp {a b : ℝ} :
    ContDiff ℝ ∞ (smoothClamp a b) := by
  have hL : ContDiff ℝ ∞ (smoothClampLeft a) :=
    (contDiff_const.mul (contDiff_const.sub
      (Real.smoothTransition.contDiff.comp
        ((contDiff_id.sub contDiff_const).div_const (a / 2))))).add
      (contDiff_id.mul (Real.smoothTransition.contDiff.comp
        ((contDiff_id.sub contDiff_const).div_const (a / 2))))
  have hR : ContDiff ℝ ∞ (smoothClampRight b) :=
    (contDiff_id.mul (contDiff_const.sub
      (Real.smoothTransition.contDiff.comp
        ((contDiff_id.sub contDiff_const).div_const b)))).add
      (contDiff_const.mul (Real.smoothTransition.contDiff.comp
        ((contDiff_id.sub contDiff_const).div_const b)))
  exact hR.comp hL

theorem smoothClamp_eq_self {a b y : ℝ} (ha : 0 < a) (hb : 0 < b) (hay : a ≤ y) (hyb : y ≤ b) :
    smoothClamp a b y = y := by
  have hL1 : 1 ≤ (y - a / 2) / (a / 2) := (one_le_div (half_pos ha)).2 (by linarith)
  have hL : smoothClampLeft a y = y := by
    simp only [smoothClampLeft, Real.smoothTransition.one_of_one_le hL1]
    ring
  have hR0 : (y - b) / b ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hyb) hb.le
  simp only [smoothClamp, hL, smoothClampRight, Real.smoothTransition.zero_of_nonpos hR0]
  ring

theorem smoothClamp_mem_Icc {a b y : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    a / 2 ≤ smoothClamp a b y ∧ smoothClamp a b y ≤ 2 * b := by
  have hb : 0 < b := ha.trans_le hab
  have hL_ge : a / 2 ≤ smoothClampLeft a y := by
    let τ := Real.smoothTransition ((y - a / 2) / (a / 2))
    have hτ0 : 0 ≤ τ := Real.smoothTransition.nonneg _
    have hτ1 : τ ≤ 1 := Real.smoothTransition.le_one _
    rcases le_or_gt y (a / 2) with hy | hy
    · have ht0 : (y - a / 2) / (a / 2) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hy) (half_pos ha).le
      have hτ_eq : τ = 0 := Real.smoothTransition.zero_of_nonpos ht0
      change a / 2 ≤ a * (1 - τ) + y * τ
      rw [hτ_eq]; linarith
    · change a / 2 ≤ a * (1 - τ) + y * τ
      nlinarith
  rcases le_or_gt (smoothClampLeft a y) (2 * b) with hz | hz
  · let z := smoothClampLeft a y
    let τ := Real.smoothTransition ((z - b) / b)
    have hτ0 : 0 ≤ τ := Real.smoothTransition.nonneg _
    have hτ1 : τ ≤ 1 := Real.smoothTransition.le_one _
    change a / 2 ≤ z * (1 - τ) + b * τ ∧ z * (1 - τ) + b * τ ≤ 2 * b
    have hba2 : a / 2 ≤ b := by linarith
    constructor <;> nlinarith
  · have h1 : 1 ≤ (smoothClampLeft a y - b) / b := (one_le_div hb).2 (by linarith)
    have hR : smoothClamp a b y = b := by
      simp only [smoothClamp, smoothClampRight, Real.smoothTransition.one_of_one_le h1]
      ring
    rw [hR]
    exact ⟨by linarith, by linarith⟩

private theorem smoothClamp_const_left {a b y : ℝ} (ha : 0 < a) (hab : a ≤ b) (hy : y < a / 2) :
    smoothClamp a b y = a := by
  have hb : 0 < b := ha.trans_le hab
  have h0 : (y - a / 2) / (a / 2) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hy.le) (half_pos ha).le
  have hL : smoothClampLeft a y = a := by
    simp only [smoothClampLeft, Real.smoothTransition.zero_of_nonpos h0]
    ring
  have hR0 : (a - b) / b ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hab) hb.le
  simp only [smoothClamp, hL, smoothClampRight, Real.smoothTransition.zero_of_nonpos hR0]
  ring

private theorem smoothClamp_const_right {a b y : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hy : 2 * b < y) : smoothClamp a b y = b := by
  have hb : 0 < b := ha.trans_le hab
  have hL1 : 1 ≤ (y - a / 2) / (a / 2) := (one_le_div (half_pos ha)).2 (by linarith)
  have hL : smoothClampLeft a y = y := by
    simp only [smoothClampLeft, Real.smoothTransition.one_of_one_le hL1]
    ring
  have hR1 : 1 ≤ (y - b) / b := (one_le_div hb).2 (by linarith)
  simp only [smoothClamp, hL, smoothClampRight, Real.smoothTransition.one_of_one_le hR1]
  ring

/-- Global `C³` derivative bounds for `smoothClamp a b` on all of `ℝ`. -/
theorem exists_smoothClamp_c3_bounds {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∃ M_Φ : ℝ, 0 ≤ M_Φ ∧
      ∀ m ≤ 3, ∀ y : ℝ, ‖iteratedFDeriv ℝ m (smoothClamp a b) y‖ ≤ M_Φ := by
  have hb : 0 < b := ha.trans_le hab
  have hcd : ContDiff ℝ ∞ (smoothClamp a b) := contDiff_smoothClamp
  let K : Set ℝ := Icc (a / 2 - 1) (2 * b + 1)
  have hK_cpt : IsCompact K := isCompact_Icc
  have hK_ne : K.Nonempty := ⟨a, by linarith, by linarith⟩
  have hbm : ∀ m : Fin 4, ∃ M : ℝ, 0 ≤ M ∧
      ∀ y ∈ K, ‖iteratedFDeriv ℝ m.1 (smoothClamp a b) y‖ ≤ M := fun m ↦ by
    have hc : Continuous (fun y ↦ ‖iteratedFDeriv ℝ m.1 (smoothClamp a b) y‖) :=
      (hcd.continuous_iteratedFDeriv (m := m.1) (by simp)).norm
    obtain ⟨y₀, -, hy₀⟩ := hK_cpt.exists_isMaxOn hK_ne hc.continuousOn
    exact ⟨‖iteratedFDeriv ℝ m.1 (smoothClamp a b) y₀‖, norm_nonneg _, fun y hy ↦ hy₀ hy⟩
  choose Mm hMm_nn hMm using hbm
  let M_Φ : ℝ := max (max a b) (Finset.univ.sup' Finset.univ_nonempty fun m : Fin 4 ↦ Mm m)
  refine ⟨M_Φ, le_trans (le_max_of_le_left ha.le) (le_max_left _ _), fun m hm y ↦ ?_⟩
  have hm4 : m < 4 := Nat.lt_succ_of_le hm
  have hMm_le : Mm ⟨m, hm4⟩ ≤ M_Φ :=
    (Finset.le_sup' (f := fun m : Fin 4 ↦ Mm m) (Finset.mem_univ ⟨m, hm4⟩)).trans
      (le_max_right _ _)
  by_cases hyK : y ∈ K
  · exact (hMm ⟨m, hm4⟩ y hyK).trans hMm_le
  · simp only [K, mem_Icc, not_and_or, not_le] at hyK
    have ha_le : |a| ≤ M_Φ := by
      rw [abs_of_pos ha]; exact (le_max_left a b).trans (le_max_left _ _)
    have hb_le : |b| ≤ M_Φ := by
      rw [abs_of_pos hb]; exact (le_max_right a b).trans (le_max_left _ _)
    rcases hyK with hyL | hyR
    · have hev : smoothClamp a b =ᶠ[𝓝 y] fun _ ↦ a :=
        Filter.eventually_of_mem (Iio_mem_nhds (by linarith : y < a / 2)) fun z hz ↦
          smoothClamp_const_left ha hab hz
      rw [← iteratedFDerivWithin_univ,
        (hev.filter_mono nhdsWithin_le_nhds).iteratedFDerivWithin_eq hev.eq_of_nhds m,
        iteratedFDerivWithin_univ]
      rcases eq_or_ne m 0 with rfl | hm0
      · simpa [norm_iteratedFDeriv_zero] using ha_le
      · rw [iteratedFDeriv_const_of_ne hm0, Pi.zero_apply, norm_zero]
        exact le_trans (le_max_of_le_left ha.le) (le_max_left _ _)
    · have hev : smoothClamp a b =ᶠ[𝓝 y] fun _ ↦ b :=
        Filter.eventually_of_mem (Ioi_mem_nhds (by linarith : 2 * b < y)) fun z hz ↦
          smoothClamp_const_right ha hab hz
      rw [← iteratedFDerivWithin_univ,
        (hev.filter_mono nhdsWithin_le_nhds).iteratedFDerivWithin_eq hev.eq_of_nhds m,
        iteratedFDerivWithin_univ]
      rcases eq_or_ne m 0 with rfl | hm0
      · simpa [norm_iteratedFDeriv_zero] using hb_le
      · rw [iteratedFDeriv_const_of_ne hm0, Pi.zero_apply, norm_zero]
        exact le_trans (le_max_of_le_left ha.le) (le_max_left _ _)

end SmoothClamp

/-! ## Section 2: Supercritical `W^{2,s}` Composition with Smooth Bounded Maps -/

section SmoothCompWkp

private lemma abs_iteratedDeriv_le_of_bnd {Φ : ℝ → ℝ} {M : ℝ}
    (hΦ_bnd : ∀ m ≤ 3, ∀ y : ℝ, ‖iteratedFDeriv ℝ m Φ y‖ ≤ M)
    {m : ℕ} (hm : m ≤ 3) (y : ℝ) : |iteratedDeriv m Φ y| ≤ M := by
  rw [← Real.norm_eq_abs, ← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  exact hΦ_bnd m hm y

private lemma abs_iteratedDeriv_sub_le_of_bnd {Φ : ℝ → ℝ} {M : ℝ}
    (hΦ : ContDiff ℝ ∞ Φ)
    (hΦ_bnd : ∀ m ≤ 3, ∀ y : ℝ, ‖iteratedFDeriv ℝ m Φ y‖ ≤ M)
    {m : ℕ} (hm : m ≤ 2) (a b : ℝ) :
    |iteratedDeriv m Φ a - iteratedDeriv m Φ b| ≤ M * |a - b| := by
  have hdiff : ∀ y : ℝ, DifferentiableAt ℝ (iteratedDeriv m Φ) y := fun y ↦
    ((hΦ.of_le (by simp : ((m + 1 : ℕ) : ℕ∞ω) ≤ (∞ : ℕ∞ω))).differentiable_iteratedDeriv'
      m).differentiableAt
  have hbnd : ∀ y ∈ (univ : Set ℝ), ‖fderiv ℝ (iteratedDeriv m Φ) y‖ ≤ M := fun y _ ↦ by
    rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_eq_norm_iteratedDeriv,
      iteratedDeriv_one, ← iteratedDeriv_succ]
    exact abs_iteratedDeriv_le_of_bnd hΦ_bnd (by omega) y
  simpa only [Real.norm_eq_abs] using
    convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun y _ ↦ hdiff y) hbnd trivial trivial
      (x := b) (y := a)

private lemma lp_norm_le_of_ae_const_sb {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {s : ℝ≥0∞} [Fact (1 ≤ s)] (hs_top : s ≠ ⊤) [IsFiniteMeasure (volume.restrict Ω)]
    {F : Type} [NormedAddCommGroup F] (v : Lp F s (volume.restrict Ω))
    {K : ℝ} (hK : 0 ≤ K) (hpt : ∀ᵐ x ∂volume.restrict Ω, ‖v x‖ ≤ K) :
    ‖v‖ ≤ K * ((volume.restrict Ω) univ ^ (1 / s.toReal)).toReal := by
  have hs_pos : 0 < s.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hs_top
  rw [Lp.norm_def]
  have hle : eLpNorm (v : EuclideanSpace ℝ (Fin n) → F) s (volume.restrict Ω) ≤
      ENNReal.ofReal K * (volume.restrict Ω) univ ^ (1 / s.toReal) := by
    rw [mul_comm, one_div]
    exact eLpNorm_le_of_ae_bound (p := s) (Lp.aestronglyMeasurable v) hpt
  have hfin : ENNReal.ofReal K * (volume.restrict Ω) univ ^ (1 / s.toReal) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by positivity) (measure_ne_top _ _))
  exact (ENNReal.toReal_mono hfin hle).trans_eq (by
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hK])

private lemma lp_const_bound_sb {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {s : ℝ≥0∞} [Fact (1 ≤ s)] (hs_top : s ≠ ⊤) [IsFiniteMeasure (volume.restrict Ω)]
    {F : Type} [NormedAddCommGroup F] (f : EuclideanSpace ℝ (Fin n) → F)
    {K : ℝ} (hK : 0 ≤ K) (hf_m : AEStronglyMeasurable f (volume.restrict Ω))
    (hpt : ∀ᵐ x ∂volume.restrict Ω, ‖f x‖ ≤ K) :
    ∃ v : Lp F s (volume.restrict Ω),
      (v : EuclideanSpace ℝ (Fin n) → F) =ᵐ[volume.restrict Ω] f ∧
      ‖v‖ ≤ K * ((volume.restrict Ω) univ ^ (1 / s.toReal)).toReal := by
  have hmem : MemLp f s (volume.restrict Ω) := MemLp.of_bound hf_m K hpt
  refine ⟨hmem.toLp f, hmem.coeFn_toLp, lp_norm_le_of_ae_const_sb hs_top _ hK ?_⟩
  filter_upwards [hmem.coeFn_toLp, hpt] with x h1 h2; rwa [h1]

private lemma lp_dom_bound_sb {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {s : ℝ≥0∞} {F G : Type} [NormedAddCommGroup F] [NormedAddCommGroup G]
    (f : EuclideanSpace ℝ (Fin n) → F) (g : Lp G s (volume.restrict Ω))
    {c : ℝ} (hc : 0 ≤ c) (hf_m : AEStronglyMeasurable f (volume.restrict Ω))
    (hpt : ∀ᵐ x ∂volume.restrict Ω, ‖f x‖ ≤ c * ‖g x‖) :
    ∃ v : Lp F s (volume.restrict Ω),
      (v : EuclideanSpace ℝ (Fin n) → F) =ᵐ[volume.restrict Ω] f ∧ ‖v‖ ≤ c * ‖g‖ := by
  have hmem : MemLp f s (volume.restrict Ω) :=
    ((Lp.memLp g).norm.const_mul c).of_le hf_m
      (hpt.mono fun x hx ↦ hx.trans_eq (Real.norm_of_nonneg (by positivity)).symm)
  refine ⟨hmem.toLp f, hmem.coeFn_toLp,
    Lp.norm_le_mul_norm_of_ae_le_mul (f := hmem.toLp f) (g := g) (c := c)
      (by filter_upwards [hmem.coeFn_toLp, hpt] with x h1 h2; rwa [h1])⟩

private lemma wkp2_mk_of_weak_sb {n : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin n))}
    {s : ℝ≥0∞} [Fact (1 ≤ s)]
    (v₀ : Lp ℝ s (volume.restrict Omega))
    (v₁ : Lp (EuclideanSpace ℝ (Fin n)) s (volume.restrict Omega))
    (v₂ : Lp (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) s
      (volume.restrict Omega))
    (h1 : HasWeakFDerivOn volume Omega v₀ (fun x ↦ innerSL ℝ (v₁ x)))
    (h2 : HasWeakFDerivOn volume Omega v₁ v₂) :
    ∃ gW : Wkp volume Omega s 2,
      Wkp.value 2 gW = v₀ ∧
      Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 gW) = v₁ ∧
      Wkp.iteratedGradient 1 gW = v₂ ∧
      ‖gW‖ ≤ ‖v₀‖ + ‖v₁‖ + ‖v₂‖ := by
  let gW₁ : Wkp volume Omega s 1 := W1p.mk v₀ v₁ h1
  have hval₁ : Wkp.value 1 gW₁ = v₀ := (Wkp.value_one gW₁).trans (W1p.value_mk v₀ v₁ h1)
  have hgrad₁ : Wkp.iteratedGradient 0 gW₁ = v₁ :=
    (Wkp.iteratedGradient_zero gW₁).trans (W1p.gradient_mk v₀ v₁ h1)
  have hg2 : HasWeakFDerivOn volume Omega (Wkp.iteratedGradient 0 gW₁) v₂ := hgrad₁ ▸ h2
  let gW : Wkp volume Omega s 2 := Wkp.mk 0 gW₁ v₂ hg2
  refine ⟨gW, (Wkp.value_mk 0 gW₁ v₂ hg2).trans hval₁, ?_,
    Wkp.iteratedGradient_mk 0 gW₁ v₂ hg2, ?_⟩
  · rw [Wkp.lowerOrder_mk 0 gW₁ v₂ hg2]; exact hgrad₁
  · have hle1 := Wkp.norm_le_norm_lowerOrder_add_norm_iteratedGradient 1 gW
    rw [Wkp.lowerOrder_mk 0 gW₁ v₂ hg2, Wkp.iteratedGradient_mk 0 gW₁ v₂ hg2] at hle1
    have hle0 : ‖gW₁‖ ≤ ‖v₀‖ + ‖v₁‖ := by
      have h := W1p.norm_le_norm_value_add_norm_gradient (W1p.mk v₀ v₁ h1)
      rwa [W1p.value_mk, W1p.gradient_mk] at h
    exact hle1.trans (add_le_add_left hle0 ‖v₂‖)

private lemma wkp2_norm_le_sum_sb {n : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin n))}
    {s : ℝ≥0∞} [Fact (1 ≤ s)] (u : Wkp volume Omega s 2) :
    ‖u‖ ≤ ‖Wkp.value 2 u‖ + ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)‖ +
      ‖Wkp.iteratedGradient 1 u‖ := by
  have h1 := Wkp.norm_le_norm_lowerOrder_add_norm_iteratedGradient 1 u
  have h0 := W1p.norm_le_norm_value_add_norm_gradient (Wkp.lowerOrder 1 u)
  have hv : W1p.value (Wkp.lowerOrder 1 u) = Wkp.value 2 u := Wkp.value_lowerOrder_one u
  have hg : W1p.gradient (Wkp.lowerOrder 1 u) = Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) :=
    (Wkp.iteratedGradient_zero (Wkp.lowerOrder 1 u)).symm
  rw [hv, hg] at h0
  exact h1.trans (add_le_add_left h0 _)

private lemma bilin_memLp_helper_sb {n : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin n))}
    {s s' : ℝ≥0∞} [Fact (1 ≤ s)] [Fact (1 ≤ s')]
    (hs'_top : s' ≠ ⊤) (hs_top : s ≠ ⊤) (hconj : s'⁻¹ + s⁻¹ ≤ 1)
    {lsm : ℝ →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {df : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {dg : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (hf : HasWeakFDerivOn volume Omega f df) (hg : HasWeakFDerivOn volume Omega g dg)
    (h1 : ∀ K, IsCompact K → K ⊆ Omega → MemLp f s' (volume.restrict K))
    (h2 : ∀ K, IsCompact K → K ⊆ Omega → MemLp df s' (volume.restrict K))
    (h3 : ∀ K, IsCompact K → K ⊆ Omega → MemLp g s (volume.restrict K))
    (h4 : ∀ K, IsCompact K → K ⊆ Omega → MemLp dg s (volume.restrict K)) :
    HasWeakFDerivOn volume Omega (fun x ↦ lsm (f x) (g x))
      (fun x ↦ lsm.precompL _ (df x) (g x) + lsm.precompR _ (f x) (dg x)) :=
  hf.bilin_of_memLp lsm hs'_top hs'_top hs_top hs_top hconj hconj hconj hg h1 h2 h3 h4

private lemma precompL_lp1_bound_sb {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩo : IsOpen Ω) {s : ℝ≥0∞} [Fact (1 ≤ s)] (hs_top : s ≠ ⊤)
    [IsFiniteMeasure (volume.restrict Ω)]
    {Φ : ℝ → ℝ} (hΦ2_cd : ContDiff ℝ (1 : ℕ∞ω) (deriv (deriv Φ)))
    {M_Φ C_M M_hol_n nw1 nw2 nd : ℝ}
    (hMΦ : 0 ≤ M_Φ) (hCM : 0 ≤ C_M) (hMhol : 0 ≤ M_hol_n)
    (hn1 : 0 ≤ nw1) (hn2 : 0 ≤ nw2) (hnd : 0 ≤ nd)
    (hΦ2 : ∀ y : ℝ, |deriv (deriv Φ) y| ≤ M_Φ)
    (hΦ2_lip : ∀ a b : ℝ, |deriv (deriv Φ) a - deriv (deriv Φ) b| ≤ M_Φ * |a - b|)
    (w_rep₁ w_rep₂ : EuclideanSpace ℝ (Fin n) → ℝ)
    (hw1_c : ContinuousOn w_rep₁ (closure Ω)) (hw2_c : ContinuousOn w_rep₂ (closure Ω))
    (hw_diff : ∀ x ∈ closure Ω, |w_rep₁ x - w_rep₂ x| ≤ M_hol_n * nd)
    (G1 G2 : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hG1_c : ContinuousOn G1 (closure Ω)) (hG2_c : ContinuousOn G2 (closure Ω))
    (hG1_b : ∀ x ∈ closure Ω, ‖G1 x‖ ≤ C_M * nw1)
    (hG2_b : ∀ x ∈ closure Ω, ‖G2 x‖ ≤ C_M * nw2)
    (hGd_b : ∀ x ∈ closure Ω, ‖G1 x - G2 x‖ ≤ C_M * nd) :
    ∃ Lp1 : Lp (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) s
        (volume.restrict Ω),
      (Lp1 : EuclideanSpace ℝ (Fin n) →
          (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)))
        =ᵐ[volume.restrict Ω]
        (fun x ↦
          (ContinuousLinearMap.lsmul ℝ ℝ (E := EuclideanSpace ℝ (Fin n))).precompL _
            ((deriv (deriv Φ) (w_rep₁ x)) • innerSL ℝ (G1 x)) (G1 x) -
          (ContinuousLinearMap.lsmul ℝ ℝ (E := EuclideanSpace ℝ (Fin n))).precompL _
            ((deriv (deriv Φ) (w_rep₂ x)) • innerSL ℝ (G2 x)) (G2 x)) ∧
      ‖Lp1‖ ≤ (M_Φ * C_M ^ 2 * M_hol_n * nw1 ^ 2 + M_Φ * C_M ^ 2 * (nw1 + nw2)) * nd *
        ((volume.restrict Ω) univ ^ (1 / s.toReal)).toReal := by
  let lsm := ContinuousLinearMap.lsmul ℝ ℝ (E := EuclideanSpace ℝ (Fin n))
  let F : EuclideanSpace ℝ (Fin n) →
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) := fun x ↦
    lsm.precompL _ ((deriv (deriv Φ) (w_rep₁ x)) • innerSL ℝ (G1 x)) (G1 x) -
    lsm.precompL _ ((deriv (deriv Φ) (w_rep₂ x)) • innerSL ℝ (G2 x)) (G2 x)
  let K : ℝ := (M_Φ * C_M ^ 2 * M_hol_n * nw1 ^ 2 + M_Φ * C_M ^ 2 * (nw1 + nw2)) * nd
  have hK : 0 ≤ K := by positivity
  have hpt : ∀ x ∈ Ω, ‖F x‖ ≤ K := fun x hxΩ ↦ by
    have hxc := subset_closure hxΩ
    have hg1x := hG1_b x hxc
    have hg2x := hG2_b x hxc
    have hgx_d := hGd_b x hxc
    have hdd_d : |deriv (deriv Φ) (w_rep₁ x) - deriv (deriv Φ) (w_rep₂ x)| ≤
        M_Φ * M_hol_n * nd :=
      ((hΦ2_lip _ _).trans (mul_le_mul_of_nonneg_left (hw_diff x hxc) hMΦ)).trans_eq (by ring)
    refine ContinuousLinearMap.opNorm_le_bound _ hK fun v ↦ ?_
    change ‖(deriv (deriv Φ) (w_rep₁ x) * ⟪G1 x, v⟫_ℝ) • G1 x -
        (deriv (deriv Φ) (w_rep₂ x) * ⟪G2 x, v⟫_ℝ) • G2 x‖ ≤ K * ‖v‖
    have h3 : (deriv (deriv Φ) (w_rep₁ x) * ⟪G1 x, v⟫_ℝ) • G1 x -
          (deriv (deriv Φ) (w_rep₂ x) * ⟪G2 x, v⟫_ℝ) • G2 x =
        ((deriv (deriv Φ) (w_rep₁ x) - deriv (deriv Φ) (w_rep₂ x)) *
          ⟪G1 x, v⟫_ℝ) • G1 x +
        (deriv (deriv Φ) (w_rep₂ x) * ⟪G1 x - G2 x, v⟫_ℝ) • G1 x +
        (deriv (deriv Φ) (w_rep₂ x) * ⟪G2 x, v⟫_ℝ) • (G1 x - G2 x) := by
      simp only [sub_mul, mul_sub, inner_sub_left, sub_smul, smul_sub]; abel
    rw [h3]
    have n1 : ‖((deriv (deriv Φ) (w_rep₁ x) - deriv (deriv Φ) (w_rep₂ x)) *
          ⟪G1 x, v⟫_ℝ) • G1 x‖ ≤ (M_Φ * C_M ^ 2 * M_hol_n * nw1 ^ 2 * nd) * ‖v‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul]
      calc |deriv (deriv Φ) (w_rep₁ x) - deriv (deriv Φ) (w_rep₂ x)| *
            |⟪G1 x, v⟫_ℝ| * ‖G1 x‖
          ≤ (M_Φ * M_hol_n * nd) * (‖G1 x‖ * ‖v‖) * ‖G1 x‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul hdd_d
              (abs_real_inner_le_norm _ _) (abs_nonneg _) (by positivity)) (norm_nonneg _)
        _ = M_Φ * M_hol_n * nd * ‖G1 x‖ ^ 2 * ‖v‖ := by ring
        _ ≤ M_Φ * M_hol_n * nd * (C_M * nw1) ^ 2 * ‖v‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (norm_nonneg _) hg1x 2) (by positivity)) (norm_nonneg _)
        _ = _ := by ring
    have n2 : ‖(deriv (deriv Φ) (w_rep₂ x) * ⟪G1 x - G2 x, v⟫_ℝ) • G1 x‖ ≤
        (M_Φ * C_M ^ 2 * nw1 * nd) * ‖v‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul]
      calc |deriv (deriv Φ) (w_rep₂ x)| * |⟪G1 x - G2 x, v⟫_ℝ| * ‖G1 x‖
          ≤ M_Φ * (‖G1 x - G2 x‖ * ‖v‖) * ‖G1 x‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul (hΦ2 _)
              (abs_real_inner_le_norm _ _) (abs_nonneg _) hMΦ) (norm_nonneg _)
        _ ≤ M_Φ * (C_M * nd * ‖v‖) * (C_M * nw1) :=
            mul_le_mul (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hgx_d (norm_nonneg _)) hMΦ)
              hg1x (norm_nonneg _) (by positivity)
        _ = _ := by ring
    have n3 : ‖(deriv (deriv Φ) (w_rep₂ x) * ⟪G2 x, v⟫_ℝ) • (G1 x - G2 x)‖ ≤
        (M_Φ * C_M ^ 2 * nw2 * nd) * ‖v‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul]
      calc |deriv (deriv Φ) (w_rep₂ x)| * |⟪G2 x, v⟫_ℝ| * ‖G1 x - G2 x‖
          ≤ M_Φ * (‖G2 x‖ * ‖v‖) * ‖G1 x - G2 x‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul (hΦ2 _)
              (abs_real_inner_le_norm _ _) (abs_nonneg _) hMΦ) (norm_nonneg _)
        _ ≤ M_Φ * (C_M * nw2 * ‖v‖) * (C_M * nd) :=
            mul_le_mul (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hg2x (norm_nonneg _)) hMΦ)
              hgx_d (norm_nonneg _) (by positivity)
        _ = _ := by ring
    have hK_eq : K * ‖v‖ =
        (M_Φ * C_M ^ 2 * M_hol_n * nw1 ^ 2 * nd) * ‖v‖ +
        (M_Φ * C_M ^ 2 * nw1 * nd) * ‖v‖ +
        (M_Φ * C_M ^ 2 * nw2 * nd) * ‖v‖ := by dsimp only [K]; ring
    rw [hK_eq]
    exact ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (le_refl _))).trans
      (add_le_add (add_le_add n1 n2) n3)
  have hco : ∀ (wr : EuclideanSpace ℝ (Fin n) → ℝ)
      (Gr : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)),
      ContinuousOn wr (closure Ω) → ContinuousOn Gr (closure Ω) →
      ContinuousOn (fun x ↦ lsm.precompL _
        ((deriv (deriv Φ) (wr x)) • innerSL ℝ (Gr x)) (Gr x)) Ω := fun wr Gr hwc hGc ↦ by
    have hT : ContinuousOn (fun x ↦ (deriv (deriv Φ) (wr x)) • innerSL ℝ (Gr x)) Ω :=
      (hΦ2_cd.continuous.comp_continuousOn (hwc.mono subset_closure)).smul
        ((innerSL ℝ).continuous.comp_continuousOn (hGc.mono subset_closure))
    exact ContinuousOn.clm_apply
      ((lsm.precompL (EuclideanSpace ℝ (Fin n))).continuous.comp_continuousOn hT)
      (hGc.mono subset_closure)
  have h_mem : MemLp F s (volume.restrict Ω) :=
    MemLp.of_bound
      (((hco w_rep₁ G1 hw1_c hG1_c).sub (hco w_rep₂ G2 hw2_c hG2_c)).aestronglyMeasurable
        hΩo.measurableSet) K ((ae_restrict_mem hΩo.measurableSet).mono hpt)
  refine ⟨h_mem.toLp F, h_mem.coeFn_toLp, ?_⟩
  refine lp_norm_le_of_ae_const_sb hs_top _ hK ?_
  filter_upwards [ae_restrict_mem hΩo.measurableSet, h_mem.coeFn_toLp] with x hxΩ hx_eq
  rw [hx_eq]; exact hpt x hxΩ

private lemma clm_split_sb {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T1 T2 : E →L[ℝ] E) (c1 c2 : ℝ) (g1 g2 : E →L[ℝ] E) :
    (T1 + ContinuousLinearMap.precompR E (ContinuousLinearMap.lsmul ℝ ℝ) c1 g1) -
      (T2 + ContinuousLinearMap.precompR E (ContinuousLinearMap.lsmul ℝ ℝ) c2 g2) =
    (T1 - T2) +
      ContinuousLinearMap.precompR E (ContinuousLinearMap.lsmul ℝ ℝ) (c1 - c2) g1 +
      ContinuousLinearMap.precompR E (ContinuousLinearMap.lsmul ℝ ℝ) c2 (g1 - g2) := by
  ext v
  change (T1 v + c1 • g1 v) - (T2 v + c2 • g2 v) =
    (T1 v - T2 v) + (c1 - c2) • g1 v + c2 • (g1 v - g2 v)
  rw [sub_smul, smul_sub]
  abel

private lemma compWkp_lip_alg_sb {A B C D E F G w1 w2 d : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hE : 0 ≤ E) (hF : 0 ≤ F) (hG : 0 ≤ G)
    (hw1 : 0 ≤ w1) (hw2 : 0 ≤ w2) (hd : 0 ≤ d) :
    (A + B * w1 + C + (D * w1 ^ 2 + E * (w1 + w2)) + F * w1 + G) * d ≤
      (A + B + C + D + 2 * E + F + G) * (1 + w1 + w2 + w1 ^ 2) * d := by
  refine mul_le_mul_of_nonneg_right ?_ hd
  set T : ℝ := 1 + w1 + w2 + w1 ^ 2
  have h1T : (1 : ℝ) ≤ T := by linarith [sq_nonneg w1]
  have hw1T : w1 ≤ T := by linarith [sq_nonneg w1]
  have hw12T : w1 ^ 2 ≤ T := by linarith
  have h12T : w1 + w2 ≤ 2 * T := by linarith [sq_nonneg w1]
  have ha : A ≤ A * T := le_mul_of_one_le_right hA h1T
  have hb : B * w1 ≤ B * T := mul_le_mul_of_nonneg_left hw1T hB
  have hc : C ≤ C * T := le_mul_of_one_le_right hC h1T
  have hdd : D * w1 ^ 2 ≤ D * T := mul_le_mul_of_nonneg_left hw12T hD
  have he : E * (w1 + w2) ≤ (2 * E) * T :=
    (mul_le_mul_of_nonneg_left h12T hE).trans_eq (by ring)
  have hf : F * w1 ≤ F * T := mul_le_mul_of_nonneg_left hw1T hF
  have hg : G ≤ G * T := le_mul_of_one_le_right hG h1T
  calc A + B * w1 + C + (D * w1 ^ 2 + E * (w1 + w2)) + F * w1 + G
      ≤ A * T + B * T + C * T + (D * T + 2 * E * T) + F * T + G * T :=
        add_le_add (add_le_add (add_le_add (add_le_add (add_le_add ha hb) hc)
          (add_le_add hdd he)) hf) hg
    _ = (A + B + C + D + 2 * E + F + G) * T := by ring

private lemma compWkp_lip_sb
    {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {s : ℝ≥0∞} [Fact (1 ≤ s)] (hs_top : s ≠ ⊤)
    (M_hol : Wkp volume ⟨Ω, hΩo⟩ s 2 →L[ℝ] HolderSpace (1 / 2 : ℝ≥0) (closure Ω) ℝ)
    (C_M M_Φ : ℝ) (hCM_nn : 0 ≤ C_M) (hMΦ : 0 ≤ M_Φ)
    (Φ : ℝ → ℝ) (hΦ1_cd : ContDiff ℝ (1 + 1) (deriv Φ))
    (hΦ2_cd : ContDiff ℝ 1 (deriv (deriv Φ)))
    (hΦ1 : ∀ y : ℝ, |deriv Φ y| ≤ M_Φ) (hΦ2 : ∀ y : ℝ, |deriv (deriv Φ) y| ≤ M_Φ)
    (hΦ0_lip : ∀ a b : ℝ, |Φ a - Φ b| ≤ M_Φ * |a - b|)
    (hΦ1_lip : ∀ a b : ℝ, |deriv Φ a - deriv Φ b| ≤ M_Φ * |a - b|)
    (hΦ2_lip : ∀ a b : ℝ, |deriv (deriv Φ) a - deriv (deriv Φ) b| ≤ M_Φ * |a - b|)
    (G_map : Wkp volume ⟨Ω, hΩo⟩ s 2 → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hG_sub : ∀ wW₁ wW₂, ∀ x ∈ closure Ω, G_map (wW₁ - wW₂) x = G_map wW₁ x - G_map wW₂ x)
    (hG_cont : ∀ wW, ContinuousOn (G_map wW) (closure Ω))
    (hG_bnd : ∀ wW, ∀ x ∈ closure Ω, ‖G_map wW x‖ ≤ C_M * ‖wW‖)
    (w_rep : Wkp volume ⟨Ω, hΩo⟩ s 2 → EuclideanSpace ℝ (Fin n) → ℝ)
    (hw_rep_cont : ∀ wW, ContinuousOn (w_rep wW) (closure Ω))
    (hw_rep_diff : ∀ wW₁ wW₂, ∀ x ∈ closure Ω, |w_rep wW₁ x - w_rep wW₂ x| ≤ ‖M_hol‖ * ‖wW₁ - wW₂‖)
    (compWkp : Wkp volume ⟨Ω, hΩo⟩ s 2 → Wkp volume ⟨Ω, hΩo⟩ s 2)
    (hcw_val : ∀ wW, (Wkp.value 2 (compWkp wW) : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict Ω]
      fun x ↦ Φ (w_rep wW x))
    (hcw_g0 : ∀ wW, (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 (compWkp wW)) :
        EuclideanSpace ℝ (Fin n) → _) =ᵐ[volume.restrict Ω]
      fun x ↦ deriv Φ (w_rep wW x) • G_map wW x)
    (hcw_g1 : ∀ wW, (Wkp.iteratedGradient 1 (compWkp wW) :
        EuclideanSpace ℝ (Fin n) → _) =ᵐ[volume.restrict Ω]
      fun x ↦
        (ContinuousLinearMap.precompL (EuclideanSpace ℝ (Fin n)) (ContinuousLinearMap.lsmul ℝ ℝ)
          (deriv (deriv Φ) (w_rep wW x) • innerSL ℝ (G_map wW x))) (G_map wW x) +
        (ContinuousLinearMap.precompR (EuclideanSpace ℝ (Fin n)) (ContinuousLinearMap.lsmul ℝ ℝ)
          (deriv Φ (w_rep wW x))) (Wkp.iteratedGradient 1 wW x))
    (wW₁ wW₂ : Wkp volume ⟨Ω, hΩo⟩ s 2) :
    let V_s : ℝ := ((volume.restrict Ω) univ ^ (1 / s.toReal)).toReal
    let C_lip : ℝ :=
      M_Φ * ‖M_hol‖ * V_s +
      M_Φ * C_M * ‖M_hol‖ * V_s + M_Φ * C_M * V_s +
      M_Φ * C_M ^ 2 * ‖M_hol‖ * V_s + 2 * M_Φ * C_M ^ 2 * V_s +
      M_Φ * ‖M_hol‖ + M_Φ
    ‖compWkp wW₁ - compWkp wW₂‖ ≤
      C_lip * (1 + ‖wW₁‖ + ‖wW₂‖ + ‖wW₁‖ ^ 2) * ‖wW₁ - wW₂‖ := by
  have : IsFiniteMeasure (volume.restrict Ω) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hΩb.measure_lt_top⟩
  let Omega : Opens (EuclideanSpace ℝ (Fin n)) := ⟨Ω, hΩo⟩
  let V_s : ℝ := ((volume.restrict Ω) univ ^ (1 / s.toReal)).toReal
  have hVs_nn : 0 ≤ V_s := ENNReal.toReal_nonneg
  let lsm : ℝ →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    ContinuousLinearMap.lsmul ℝ ℝ
  let C_lip : ℝ :=
    M_Φ * ‖M_hol‖ * V_s +
    M_Φ * C_M * ‖M_hol‖ * V_s + M_Φ * C_M * V_s +
    M_Φ * C_M ^ 2 * ‖M_hol‖ * V_s + 2 * M_Φ * C_M ^ 2 * V_s +
    M_Φ * ‖M_hol‖ + M_Φ
  have hnorm_sub := wkp2_norm_le_sum_sb (compWkp wW₁ - compWkp wW₂)
  have hv0_eq : Wkp.value 2 (compWkp wW₁ - compWkp wW₂) =
      Wkp.value 2 (compWkp wW₁) - Wkp.value 2 (compWkp wW₂) := by
    rw [← Wkp.valueL_apply (mu := volume) (Omega := Omega) (p := s) 2, map_sub,
      Wkp.valueL_apply (mu := volume) (Omega := Omega) (p := s) 2,
      Wkp.valueL_apply (mu := volume) (Omega := Omega) (p := s) 2]
  have hg0_eq : Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 (compWkp wW₁ - compWkp wW₂)) =
      Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 (compWkp wW₁)) -
        Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 (compWkp wW₂)) := by
    have hsub1 : Wkp.lowerOrder 1 (compWkp wW₁ - compWkp wW₂) =
        Wkp.lowerOrder 1 (compWkp wW₁) - Wkp.lowerOrder 1 (compWkp wW₂) := by
      rw [← Wkp.lowerOrderL_apply (mu := volume) (Omega := Omega) (p := s) 1, map_sub,
        Wkp.lowerOrderL_apply (mu := volume) (Omega := Omega) (p := s) 1,
        Wkp.lowerOrderL_apply (mu := volume) (Omega := Omega) (p := s) 1]
    rw [hsub1, ← Wkp.iteratedGradientL_apply (mu := volume) (Omega := Omega) (p := s) 0,
      map_sub,
      Wkp.iteratedGradientL_apply (mu := volume) (Omega := Omega) (p := s) 0,
      Wkp.iteratedGradientL_apply (mu := volume) (Omega := Omega) (p := s) 0]
  have hg1_eq : Wkp.iteratedGradient 1 (compWkp wW₁ - compWkp wW₂) =
      Wkp.iteratedGradient 1 (compWkp wW₁) - Wkp.iteratedGradient 1 (compWkp wW₂) := by
    rw [← Wkp.iteratedGradientL_apply (mu := volume) (Omega := Omega) (p := s) 1,
      map_sub,
      Wkp.iteratedGradientL_apply (mu := volume) (Omega := Omega) (p := s) 1,
      Wkp.iteratedGradientL_apply (mu := volume) (Omega := Omega) (p := s) 1]
  have hnd : 0 ≤ ‖wW₁ - wW₂‖ := norm_nonneg _
  have hn1 : 0 ≤ ‖wW₁‖ := norm_nonneg _
  have hn2 : 0 ≤ ‖wW₂‖ := norm_nonneg _
  have h0_le : ‖Wkp.value 2 (compWkp wW₁ - compWkp wW₂)‖ ≤
      (M_Φ * ‖M_hol‖ * V_s) * ‖wW₁ - wW₂‖ := by
    rw [hv0_eq]
    refine (lp_norm_le_of_ae_const_sb hs_top _
      (K := M_Φ * ‖M_hol‖ * ‖wW₁ - wW₂‖) (by positivity) ?_).trans_eq
      (by simp only [Opens.coe_mk, V_s]; ring)
    filter_upwards [ae_restrict_mem hΩo.measurableSet,
      Lp.coeFn_sub (Wkp.value 2 (compWkp wW₁)) (Wkp.value 2 (compWkp wW₂)),
      hcw_val wW₁, hcw_val wW₂] with x hxΩ hsub h1 h2
    rw [hsub, Pi.sub_apply, h1, h2, Real.norm_eq_abs]
    exact (hΦ0_lip (w_rep wW₁ x) (w_rep wW₂ x)).trans
      ((mul_le_mul_of_nonneg_left (hw_rep_diff wW₁ wW₂ x (subset_closure hxΩ)) hMΦ).trans_eq
        (by ring))
  have h1_le : ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 (compWkp wW₁ - compWkp wW₂))‖ ≤
      (M_Φ * C_M * ‖M_hol‖ * V_s * ‖wW₁‖ + M_Φ * C_M * V_s) * ‖wW₁ - wW₂‖ := by
    rw [hg0_eq]
    refine (lp_norm_le_of_ae_const_sb hs_top _
      (K := (M_Φ * C_M * ‖M_hol‖ * ‖wW₁‖ + M_Φ * C_M) * ‖wW₁ - wW₂‖)
      (by positivity) ?_).trans_eq (by simp only [Opens.coe_mk, V_s]; ring)
    filter_upwards [ae_restrict_mem hΩo.measurableSet,
      Lp.coeFn_sub (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 (compWkp wW₁)))
        (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 (compWkp wW₂))),
      hcw_g0 wW₁, hcw_g0 wW₂] with x hxΩ hsub h1 h2
    rw [hsub, Pi.sub_apply, h1, h2]
    have hsplit : deriv Φ (w_rep wW₁ x) • G_map wW₁ x -
          deriv Φ (w_rep wW₂ x) • G_map wW₂ x =
        (deriv Φ (w_rep wW₁ x) - deriv Φ (w_rep wW₂ x)) • G_map wW₁ x +
          deriv Φ (w_rep wW₂ x) • (G_map wW₁ x - G_map wW₂ x) := by
      rw [sub_smul, smul_sub]; abel
    rw [hsplit]
    have ha : ‖(deriv Φ (w_rep wW₁ x) - deriv Φ (w_rep wW₂ x)) • G_map wW₁ x‖ ≤
        M_Φ * ‖M_hol‖ * ‖wW₁ - wW₂‖ * (C_M * ‖wW₁‖) := by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul
        (((hΦ1_lip _ _).trans (mul_le_mul_of_nonneg_left
          (hw_rep_diff wW₁ wW₂ x (subset_closure hxΩ)) hMΦ)).trans_eq (by ring))
        (hG_bnd wW₁ x (subset_closure hxΩ)) (norm_nonneg _) (by positivity)
    have hb : ‖deriv Φ (w_rep wW₂ x) • (G_map wW₁ x - G_map wW₂ x)‖ ≤
        M_Φ * (C_M * ‖wW₁ - wW₂‖) := by
      rw [norm_smul, Real.norm_eq_abs, ← hG_sub wW₁ wW₂ x (subset_closure hxΩ)]
      exact mul_le_mul (hΦ1 _) (hG_bnd (wW₁ - wW₂) x (subset_closure hxΩ))
        (norm_nonneg _) hMΦ
    exact (norm_add_le _ _).trans ((add_le_add ha hb).trans_eq (by ring))
  have h2_le : ‖Wkp.iteratedGradient 1 (compWkp wW₁ - compWkp wW₂)‖ ≤
      ((M_Φ * C_M ^ 2 * ‖M_hol‖ * V_s * ‖wW₁‖ ^ 2 +
          M_Φ * C_M ^ 2 * V_s * (‖wW₁‖ + ‖wW₂‖)) +
        M_Φ * ‖M_hol‖ * ‖wW₁‖ + M_Φ) * ‖wW₁ - wW₂‖ := by
    rw [hg1_eq]
    obtain ⟨Lp1, hLp1_ae, hLp1_n⟩ := precompL_lp1_bound_sb hΩo hs_top hΦ2_cd hMΦ hCM_nn
      (norm_nonneg M_hol) hn1 hn2 hnd hΦ2 hΦ2_lip (w_rep wW₁) (w_rep wW₂)
      (hw_rep_cont wW₁) (hw_rep_cont wW₂) (hw_rep_diff wW₁ wW₂)
      (G_map wW₁) (G_map wW₂) (hG_cont wW₁) (hG_cont wW₂)
      (hG_bnd wW₁) (hG_bnd wW₂)
      (fun x hx ↦ by rw [← hG_sub wW₁ wW₂ x hx]; exact hG_bnd (wW₁ - wW₂) x hx)
    obtain ⟨Lp2a, hLp2a_ae, hLp2a_n⟩ := lp_dom_bound_sb
      (fun x ↦ lsm.precompR _ (deriv Φ (w_rep wW₁ x) - deriv Φ (w_rep wW₂ x))
        (Wkp.iteratedGradient 1 wW₁ x))
      (Wkp.iteratedGradient 1 wW₁) (c := M_Φ * ‖M_hol‖ * ‖wW₁ - wW₂‖) (by positivity)
      ((lsm.precompR (EuclideanSpace ℝ (Fin n))).continuous₂.comp_aestronglyMeasurable₂
        (((hΦ1_cd.continuous.comp_continuousOn
          ((hw_rep_cont wW₁).mono subset_closure)).sub
          (hΦ1_cd.continuous.comp_continuousOn
            ((hw_rep_cont wW₂).mono subset_closure))).aestronglyMeasurable hΩo.measurableSet)
        (Lp.aestronglyMeasurable (Wkp.iteratedGradient 1 wW₁)))
      ((ae_restrict_mem hΩo.measurableSet).mono fun x hxΩ ↦ by
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
        change ‖(deriv Φ (w_rep wW₁ x) - deriv Φ (w_rep wW₂ x)) •
            (Wkp.iteratedGradient 1 wW₁ x v)‖ ≤ _
        rw [norm_smul, Real.norm_eq_abs]
        calc |deriv Φ (w_rep wW₁ x) - deriv Φ (w_rep wW₂ x)| *
              ‖Wkp.iteratedGradient 1 wW₁ x v‖
            ≤ (M_Φ * ‖M_hol‖ * ‖wW₁ - wW₂‖) * (‖Wkp.iteratedGradient 1 wW₁ x‖ * ‖v‖) :=
              mul_le_mul ((hΦ1_lip _ _).trans ((mul_le_mul_of_nonneg_left
                (hw_rep_diff wW₁ wW₂ x (subset_closure hxΩ)) hMΦ).trans_eq (by ring)))
                ((Wkp.iteratedGradient 1 wW₁ x).le_opNorm v) (norm_nonneg _) (by positivity)
          _ = _ := by ring)
    have hW_g1_diff : Wkp.iteratedGradient 1 (wW₁ - wW₂) =
        Wkp.iteratedGradient 1 wW₁ - Wkp.iteratedGradient 1 wW₂ := by
      rw [← Wkp.iteratedGradientL_apply (mu := volume) (Omega := Omega) (p := s) 1,
        map_sub,
        Wkp.iteratedGradientL_apply (mu := volume) (Omega := Omega) (p := s) 1,
        Wkp.iteratedGradientL_apply (mu := volume) (Omega := Omega) (p := s) 1]
    obtain ⟨Lp2b, hLp2b_ae, hLp2b_n⟩ := lp_dom_bound_sb
      (fun x ↦ lsm.precompR _ (deriv Φ (w_rep wW₂ x))
        (Wkp.iteratedGradient 1 (wW₁ - wW₂) x))
      (Wkp.iteratedGradient 1 (wW₁ - wW₂)) (c := M_Φ) hMΦ
      ((lsm.precompR (EuclideanSpace ℝ (Fin n))).continuous₂.comp_aestronglyMeasurable₂
        ((hΦ1_cd.continuous.comp_continuousOn
          ((hw_rep_cont wW₂).mono subset_closure)).aestronglyMeasurable hΩo.measurableSet)
        (Lp.aestronglyMeasurable _))
      ((ae_restrict_mem hΩo.measurableSet).mono fun x _ ↦ by
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
        change ‖deriv Φ (w_rep wW₂ x) • (Wkp.iteratedGradient 1 (wW₁ - wW₂) x v)‖ ≤ _
        rw [norm_smul, Real.norm_eq_abs]
        exact (mul_le_mul (hΦ1 _) ((Wkp.iteratedGradient 1 (wW₁ - wW₂) x).le_opNorm v)
          (norm_nonneg _) hMΦ).trans_eq (by ring))
    have hLp2b_ae' :
        (Lp2b : EuclideanSpace ℝ (Fin n) → _) =ᵐ[volume.restrict Ω]
          fun x ↦ lsm.precompR (EuclideanSpace ℝ (Fin n)) (deriv Φ (w_rep wW₂ x))
            (Wkp.iteratedGradient 1 wW₁ x - Wkp.iteratedGradient 1 wW₂ x) := by
      filter_upwards [hLp2b_ae,
        Lp.coeFn_sub (Wkp.iteratedGradient 1 wW₁) (Wkp.iteratedGradient 1 wW₂)] with x hx hwg
      rw [hx, hW_g1_diff, hwg, Pi.sub_apply]
    have heq_lp : Wkp.iteratedGradient 1 (compWkp wW₁) -
        Wkp.iteratedGradient 1 (compWkp wW₂) = Lp1 + Lp2a + Lp2b := by
      apply Lp.ext
      filter_upwards [Lp.coeFn_sub (Wkp.iteratedGradient 1 (compWkp wW₁))
          (Wkp.iteratedGradient 1 (compWkp wW₂)),
        hcw_g1 wW₁, hcw_g1 wW₂,
        Lp.coeFn_add (Lp1 + Lp2a) Lp2b, Lp.coeFn_add Lp1 Lp2a,
        hLp1_ae, hLp2a_ae, hLp2b_ae']
        with x hsub h1 h2 hadd1 hadd2 hl1 hl2a hl2b
      rw [hsub, Pi.sub_apply, h1, h2, hadd1, Pi.add_apply, hadd2, Pi.add_apply, hl1, hl2a, hl2b]
      dsimp only [lsm]
      exact clm_split_sb _ _ _ _ _ _
    rw [heq_lp]
    have hn1_g : ‖Wkp.iteratedGradient 1 wW₁‖ ≤ ‖wW₁‖ := Wkp.norm_iteratedGradient_le 1 wW₁
    have hnd_g : ‖Wkp.iteratedGradient 1 (wW₁ - wW₂)‖ ≤ ‖wW₁ - wW₂‖ :=
      Wkp.norm_iteratedGradient_le 1 (wW₁ - wW₂)
    have hLp2a_n' : ‖Lp2a‖ ≤ M_Φ * ‖M_hol‖ * ‖wW₁‖ * ‖wW₁ - wW₂‖ := by
      calc ‖Lp2a‖ ≤ M_Φ * ‖M_hol‖ * ‖wW₁ - wW₂‖ * ‖Wkp.iteratedGradient 1 wW₁‖ := hLp2a_n
        _ ≤ M_Φ * ‖M_hol‖ * ‖wW₁ - wW₂‖ * ‖wW₁‖ :=
            mul_le_mul_of_nonneg_left hn1_g (by positivity)
        _ = _ := by ring
    have hLp2b_n' : ‖Lp2b‖ ≤ M_Φ * ‖wW₁ - wW₂‖ :=
      hLp2b_n.trans (mul_le_mul_of_nonneg_left hnd_g hMΦ)
    have hLp1_n' : ‖Lp1‖ ≤
        (M_Φ * C_M ^ 2 * ‖M_hol‖ * V_s * ‖wW₁‖ ^ 2 +
          M_Φ * C_M ^ 2 * V_s * (‖wW₁‖ + ‖wW₂‖)) * ‖wW₁ - wW₂‖ := by
      exact hLp1_n.trans_eq (by dsimp only [V_s]; ring)
    calc ‖Lp1 + Lp2a + Lp2b‖ ≤ ‖Lp1‖ + ‖Lp2a‖ + ‖Lp2b‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (le_refl _))
      _ ≤ ((M_Φ * C_M ^ 2 * ‖M_hol‖ * V_s * ‖wW₁‖ ^ 2 +
            M_Φ * C_M ^ 2 * V_s * (‖wW₁‖ + ‖wW₂‖)) * ‖wW₁ - wW₂‖ +
          M_Φ * ‖M_hol‖ * ‖wW₁‖ * ‖wW₁ - wW₂‖) + M_Φ * ‖wW₁ - wW₂‖ :=
          add_le_add (add_le_add hLp1_n' hLp2a_n') hLp2b_n'
      _ = _ := by ring
  refine hnorm_sub.trans ?_
  refine (add_le_add (add_le_add h0_le h1_le) h2_le).trans ?_
  have hlin : (M_Φ * ‖M_hol‖ * V_s) * ‖wW₁ - wW₂‖ +
        (M_Φ * C_M * ‖M_hol‖ * V_s * ‖wW₁‖ + M_Φ * C_M * V_s) * ‖wW₁ - wW₂‖ +
        ((M_Φ * C_M ^ 2 * ‖M_hol‖ * V_s * ‖wW₁‖ ^ 2 +
          M_Φ * C_M ^ 2 * V_s * (‖wW₁‖ + ‖wW₂‖)) + M_Φ * ‖M_hol‖ * ‖wW₁‖ + M_Φ) *
          ‖wW₁ - wW₂‖ =
      ((M_Φ * ‖M_hol‖ * V_s) + (M_Φ * C_M * ‖M_hol‖ * V_s) * ‖wW₁‖ + (M_Φ * C_M * V_s) +
        ((M_Φ * C_M ^ 2 * ‖M_hol‖ * V_s) * ‖wW₁‖ ^ 2 +
          (M_Φ * C_M ^ 2 * V_s) * (‖wW₁‖ + ‖wW₂‖)) +
        (M_Φ * ‖M_hol‖) * ‖wW₁‖ + M_Φ) * ‖wW₁ - wW₂‖ := by ring
  rw [hlin]
  refine (@compWkp_lip_alg_sb
    (M_Φ * ‖M_hol‖ * V_s) (M_Φ * C_M * ‖M_hol‖ * V_s) (M_Φ * C_M * V_s)
    (M_Φ * C_M ^ 2 * ‖M_hol‖ * V_s) (M_Φ * C_M ^ 2 * V_s) (M_Φ * ‖M_hol‖) M_Φ
    ‖wW₁‖ ‖wW₂‖ ‖wW₁ - wW₂‖
    (by positivity) (by positivity) (by positivity) (by positivity)
    (by positivity) (by positivity) hMΦ hn1 hn2 hnd).trans_eq
    (by dsimp only [V_s]; ring)

/-- **Supercritical `W^{2,s}` (`s > n`) composition with any smooth globally `C³`-bounded map
`Φ : ℝ → ℝ`**: produces a compact Morrey embedding `M_hol : W^{2,s}(Ω) →L[ℝ] C^{0,1/2}(closure Ω)`
and a locally Lipschitz composition operator `compWkp : W^{2,s}(Ω) → W^{2,s}(Ω)` realizing
`Φ ∘ M_hol wW` on `Ω`. -/
theorem exists_wkp2_comp_smooth_sb
    {n : ℕ} (hn : 0 < n) {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hΩc : Convex ℝ Ω)
    {s : ℝ≥0∞} [Fact (1 ≤ s)] (hs : (n : ℝ≥0∞) < s) (hs_top : s ≠ ⊤)
    (Φ : ℝ → ℝ) (hΦ : ContDiff ℝ ∞ Φ) {M_Φ : ℝ} (hMΦ : 0 ≤ M_Φ)
    (hΦ_bnd : ∀ m ≤ 3, ∀ y : ℝ, ‖iteratedFDeriv ℝ m Φ y‖ ≤ M_Φ) :
    ∃ (M_hol : Wkp volume ⟨Ω, hΩo⟩ s 2 →L[ℝ] HolderSpace (1 / 2 : ℝ≥0) (closure Ω) ℝ)
      (compWkp : Wkp volume ⟨Ω, hΩo⟩ s 2 → Wkp volume ⟨Ω, hΩo⟩ s 2)
      (C_comp C_lip : ℝ),
      IsCompactOperator M_hol ∧
      0 ≤ C_comp ∧ 0 ≤ C_lip ∧
      (∀ wW, ∀ᵐ x ∂volume, ∀ hx : x ∈ Ω,
        M_hol wW ⟨x, subset_closure hx⟩ = Wkp.value 2 wW x) ∧
      (∀ wW, (Wkp.value 2 (compWkp wW) : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict Ω]
        fun x ↦ Φ (Wkp.value 2 wW x)) ∧
      (∀ wW, ‖compWkp wW‖ ≤ C_comp * (1 + ‖wW‖ + ‖wW‖ ^ 2)) ∧
      (∀ wW₁ wW₂,
        ‖compWkp wW₁ - compWkp wW₂‖ ≤
          C_lip * (1 + ‖wW₁‖ + ‖wW₂‖ + ‖wW₁‖ ^ 2) * ‖wW₁ - wW₂‖) := by
  have : IsFiniteMeasure (volume.restrict Ω) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hΩb.measure_lt_top⟩
  have hs_gt1 : 1 < s := lt_of_le_of_lt (by exact_mod_cast hn) hs
  let Omega : Opens (EuclideanSpace ℝ (Fin n)) := ⟨Ω, hΩo⟩
  obtain ⟨M_hol, hMhol_cpt, hMhol_ae⟩ :=
    exists_wkp_holderEmbeddingL_sb hn hΩo hΩb hΩc hs hs_top (γ := (1 / 2 : ℝ≥0)) (by norm_num)
  obtain ⟨C_M, G_map, hCM_nn, hG_sub, hex_grad⟩ :=
    exists_wkp2_gradMorrey_sb hn hΩo hΩb hΩc hs hs_top
  let w_rep : Wkp volume Omega s 2 → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun wW x ↦ Function.extend Subtype.val (fun y : closure Ω ↦ M_hol wW y) (fun _ ↦ 0) x
  have hw_rep_eq : ∀ wW x (hx : x ∈ closure Ω), w_rep wW x = M_hol wW ⟨x, hx⟩ := fun wW x hx ↦
    Subtype.val_injective.extend_apply (fun y : closure Ω ↦ M_hol wW y) (fun _ ↦ 0) ⟨x, hx⟩
  have hw_rep_cont : ∀ wW, ContinuousOn (w_rep wW) (closure Ω) := fun wW ↦ by
    rw [continuousOn_iff_continuous_domRestrict]
    convert (M_hol wW).continuous using 1
    ext z; exact hw_rep_eq wW z.1 z.2
  have hw_rep_ae : ∀ wW,
      (Wkp.value 2 wW : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict Ω] w_rep wW :=
    fun wW ↦ (ae_restrict_iff' hΩo.measurableSet).2 ((hMhol_ae wW).mono fun x hx hxΩ ↦
      (hx hxΩ).symm.trans (hw_rep_eq wW x (subset_closure hxΩ)).symm)
  have hw_rep_diff : ∀ wW₁ wW₂ x (hx : x ∈ closure Ω),
      |w_rep wW₁ x - w_rep wW₂ x| ≤ ‖M_hol‖ * ‖wW₁ - wW₂‖ := fun wW₁ wW₂ x hx ↦ by
    rw [hw_rep_eq wW₁ x hx, hw_rep_eq wW₂ x hx, ← HolderSpace.sub_apply, ← map_sub]
    exact ((M_hol (wW₁ - wW₂)).norm_apply_le ⟨x, hx⟩).trans (M_hol.le_opNorm _)
  have hΦ1_cd : ContDiff ℝ (1 + 1 : ℕ∞ω) (deriv Φ) :=
    (hΦ.of_le (by simp : (1 + 1 + 1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).deriv'
  have hΦ2_cd : ContDiff ℝ (1 : ℕ∞ω) (deriv (deriv Φ)) := hΦ1_cd.deriv'
  have hΦ0 : ∀ y : ℝ, |Φ y| ≤ M_Φ := fun y ↦ by
    simpa [iteratedDeriv_zero] using abs_iteratedDeriv_le_of_bnd hΦ_bnd (m := 0) (by omega) y
  have hΦ1 : ∀ y : ℝ, |deriv Φ y| ≤ M_Φ := fun y ↦ by
    simpa [iteratedDeriv_one] using abs_iteratedDeriv_le_of_bnd hΦ_bnd (m := 1) (by omega) y
  have hΦ2 : ∀ y : ℝ, |deriv (deriv Φ) y| ≤ M_Φ := fun y ↦ by
    simpa [iteratedDeriv_succ, iteratedDeriv_one] using
      abs_iteratedDeriv_le_of_bnd hΦ_bnd (m := 2) (by omega) y
  have hΦ0_lip : ∀ a b : ℝ, |Φ a - Φ b| ≤ M_Φ * |a - b| := fun a b ↦
    abs_iteratedDeriv_sub_le_of_bnd hΦ hΦ_bnd (by omega : 0 ≤ 2) a b
  have hΦ1_lip : ∀ a b : ℝ, |deriv Φ a - deriv Φ b| ≤ M_Φ * |a - b| := fun a b ↦ by
    simpa [iteratedDeriv_one] using
      abs_iteratedDeriv_sub_le_of_bnd hΦ hΦ_bnd (by omega : 1 ≤ 2) a b
  have hΦ2_lip : ∀ a b : ℝ, |deriv (deriv Φ) a - deriv (deriv Φ) b| ≤ M_Φ * |a - b| :=
    fun a b ↦ by
      simpa [iteratedDeriv_succ, iteratedDeriv_one] using
        abs_iteratedDeriv_sub_le_of_bnd hΦ hΦ_bnd (by omega : 2 ≤ 2) a b
  set V_s : ℝ := ((volume.restrict Ω) univ ^ (1 / s.toReal)).toReal
  have hVs_nn : 0 ≤ V_s := ENNReal.toReal_nonneg
  set s' : ℝ≥0∞ := (1 - s⁻¹)⁻¹
  have hs'_fact : Fact (1 ≤ s') := ⟨ENNReal.one_le_inv.mpr tsub_le_self⟩
  have hs'_ne_top : s' ≠ ⊤ := by
    rw [ne_eq, ENNReal.inv_eq_top, tsub_eq_zero_iff_le]
    exact not_le.mpr (ENNReal.inv_lt_one.mpr hs_gt1)
  have hconj : s'⁻¹ + s⁻¹ ≤ 1 := by
    rw [inv_inv, tsub_add_cancel_of_le (ENNReal.inv_le_one.mpr Fact.out)]
  let lsm := ContinuousLinearMap.lsmul ℝ ℝ (E := EuclideanSpace ℝ (Fin n))
  have hex_comp : ∀ wW : Wkp volume Omega s 2,
      ∃ gW : Wkp volume Omega s 2,
        (Wkp.value 2 gW : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict Ω]
          (fun x ↦ Φ (w_rep wW x)) ∧
        (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 gW) : EuclideanSpace ℝ (Fin n) → _)
          =ᵐ[volume.restrict Ω] (fun x ↦ (deriv Φ (w_rep wW x)) • G_map wW x) ∧
        (Wkp.iteratedGradient 1 gW : EuclideanSpace ℝ (Fin n) → _) =ᵐ[volume.restrict Ω]
          (fun x ↦ lsm.precompL _ ((deriv (deriv Φ) (w_rep wW x)) •
              innerSL ℝ (G_map wW x)) (G_map wW x) +
            lsm.precompR _ (deriv Φ (w_rep wW x)) (Wkp.iteratedGradient 1 wW x)) ∧
        ‖gW‖ ≤ (M_Φ * V_s + M_Φ + M_Φ * C_M ^ 2 * V_s + M_Φ) *
          (1 + ‖wW‖ + ‖wW‖ ^ 2) := fun wW ↦ by
    obtain ⟨hg_cont, hg_bnd, hg_ae⟩ := hex_grad wW
    have hw_weak : HasWeakFDerivOn volume Omega (w_rep wW) (fun x ↦ innerSL ℝ (G_map wW x)) := by
      have h0 := Wkp.hasWeakFDerivOn_value (Wkp.lowerOrder 1 wW)
      rw [Wkp.value_one, Wkp.value_lowerOrder_one] at h0
      refine (h0.congr_ae (hw_rep_ae wW)).congr_ae_deriv ?_
      filter_upwards [hg_ae] with x hx; rw [hx]
    have h1_weak : HasWeakFDerivOn volume Omega (fun x ↦ Φ (w_rep wW x))
        (fun x ↦ innerSL ℝ ((deriv Φ (w_rep wW x)) • G_map wW x)) :=
      (hw_weak.contDiffOn_comp ((hw_rep_cont wW).mono subset_closure) isOpen_univ
        (fun _ _ ↦ (hΦ.of_le (by simp : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).contDiffWithinAt)
        (mapsTo_univ _ _)).congr_ae_deriv
        ((ae_restrict_mem hΩo.measurableSet).mono fun x _ ↦ by
          ext v
          have hd : HasDerivAt Φ (deriv Φ (w_rep wW x)) (w_rep wW x) :=
            ((hΦ.differentiable (by simp)).differentiableAt).hasDerivAt
          simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply, real_inner_smul_left,
            hd.hasFDerivAt.fderiv, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
          ring)
    let h' : ℝ → ℝ := deriv Φ
    have hh'_cd : ContDiffOn ℝ 1 h' univ := (hΦ1_cd.of_le (by simp)).contDiffOn
    let Dh' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
      fun x ↦ (deriv (deriv Φ) (w_rep wW x)) • innerSL ℝ (G_map wW x)
    have hh'_weak : HasWeakFDerivOn volume Omega (fun x ↦ h' (w_rep wW x)) Dh' :=
      (hw_weak.contDiffOn_comp ((hw_rep_cont wW).mono subset_closure) isOpen_univ
        (fun _ _ ↦ hh'_cd.contDiffWithinAt (mem_univ _)) (mapsTo_univ _ _)).congr_ae_deriv
        ((ae_restrict_mem hΩo.measurableSet).mono fun x _ ↦ by
          ext v
          have hd : HasDerivAt h' (deriv (deriv Φ) (w_rep wW x)) (w_rep wW x) :=
            ((hΦ1_cd.differentiable (by simp)).differentiableAt).hasDerivAt
          simp only [Dh', ContinuousLinearMap.comp_apply, hd.hasFDerivAt.fderiv,
            ContinuousLinearMap.toSpanSingleton_apply, smul_apply, smul_eq_mul,
            innerSL_apply_apply]
          ring)
    have hg_weak : HasWeakFDerivOn volume Omega (G_map wW) (Wkp.iteratedGradient 1 wW) :=
      (Wkp.hasWeakFDerivOn_iteratedGradient 0 wW).congr_ae hg_ae
    have hDh'_cont : ContinuousOn Dh' Ω :=
      (hΦ2_cd.continuous.comp_continuousOn ((hw_rep_cont wW).mono subset_closure)).smul
        ((innerSL ℝ).continuous.comp_continuousOn (hg_cont.mono subset_closure))
    have hB_weak : HasWeakFDerivOn volume Omega
        (fun x ↦ (deriv Φ (w_rep wW x)) • G_map wW x)
        (fun x ↦ lsm.precompL _ (Dh' x) (G_map wW x) +
          lsm.precompR _ (deriv Φ (w_rep wW x)) (Wkp.iteratedGradient 1 wW x)) :=
      @bilin_memLp_helper_sb n Omega s s' ‹_› hs'_fact hs'_ne_top hs_top hconj lsm _ _ _ _
        hh'_weak hg_weak
        (fun K hK hKΩ ↦ ((hh'_cd.continuousOn.comp ((hw_rep_cont wW).mono subset_closure)
          (mapsTo_univ _ _)).mono hKΩ |>.memLp_restrict_of_subset_isCompact hK
          hK.measurableSet Subset.rfl s'))
        (fun K hK hKΩ ↦ (hDh'_cont.mono hKΩ).memLp_restrict_of_subset_isCompact hK
          hK.measurableSet Subset.rfl s')
        (fun K hK hKΩ ↦ (hg_cont.mono (hKΩ.trans subset_closure)).memLp_restrict_of_subset_isCompact
          hK hK.measurableSet Subset.rfl s)
        (fun K _ hKΩ ↦ (Lp.memLp (Wkp.iteratedGradient 1 wW)).mono_measure
          (Measure.restrict_mono hKΩ le_rfl))
    obtain ⟨v₀, hv₀_ae, hv₀_n⟩ := lp_const_bound_sb hs_top (fun x ↦ Φ (w_rep wW x)) hMΦ
      ((hΦ.continuous.comp_continuousOn ((hw_rep_cont wW).mono subset_closure)).aestronglyMeasurable
        hΩo.measurableSet)
      ((ae_restrict_mem hΩo.measurableSet).mono fun x _ ↦ hΦ0 (w_rep wW x))
    obtain ⟨v₁, hv₁_ae, hv₁_n⟩ := lp_dom_bound_sb
      (fun x ↦ (deriv Φ (w_rep wW x)) • G_map wW x)
      (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 wW)) hMΦ
      ((hΦ1_cd.continuous.comp_continuousOn ((hw_rep_cont wW).mono subset_closure)).smul
        (hg_cont.mono subset_closure) |>.aestronglyMeasurable hΩo.measurableSet)
      (by
        filter_upwards [ae_restrict_mem hΩo.measurableSet, hg_ae] with x _ hgx
        rw [← hgx, norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hΦ1 (w_rep wW x)) (norm_nonneg _))
    have hv₁_n' : ‖v₁‖ ≤ M_Φ * ‖wW‖ := hv₁_n.trans (mul_le_mul_of_nonneg_left
      ((Wkp.norm_iteratedGradient_le 0 (Wkp.lowerOrder 1 wW)).trans (Wkp.norm_lowerOrder_le 1 wW))
      hMΦ)
    let T1 := fun x ↦ lsm.precompL _ (Dh' x) (G_map wW x)
    let T2 := fun x ↦ lsm.precompR _ (deriv Φ (w_rep wW x)) (Wkp.iteratedGradient 1 wW x)
    obtain ⟨vT1, hvT1_ae, hvT1_n⟩ := lp_const_bound_sb hs_top T1
      (K := M_Φ * C_M ^ 2 * ‖wW‖ ^ 2) (by positivity)
      (((lsm.precompL (EuclideanSpace ℝ (Fin n))).continuous₂.comp_continuousOn
        (hDh'_cont.prodMk (hg_cont.mono subset_closure))).aestronglyMeasurable hΩo.measurableSet)
      ((ae_restrict_mem hΩo.measurableSet).mono fun x hx ↦ by
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
        change ‖(deriv (deriv Φ) (w_rep wW x) * ⟪G_map wW x, v⟫_ℝ) • G_map wW x‖ ≤ _
        rw [norm_smul, Real.norm_eq_abs, abs_mul]
        have hgx_sq : ‖G_map wW x‖ ^ 2 ≤ C_M ^ 2 * ‖wW‖ ^ 2 :=
          (pow_le_pow_left₀ (norm_nonneg _) (hg_bnd x (subset_closure hx)) 2).trans_eq (by ring)
        calc |deriv (deriv Φ) (w_rep wW x)| * |⟪G_map wW x, v⟫_ℝ| * ‖G_map wW x‖
            ≤ M_Φ * (‖G_map wW x‖ * ‖v‖) * ‖G_map wW x‖ :=
              mul_le_mul_of_nonneg_right (mul_le_mul (hΦ2 (w_rep wW x))
                (abs_real_inner_le_norm _ _) (abs_nonneg _) hMΦ) (norm_nonneg _)
          _ = M_Φ * ‖G_map wW x‖ ^ 2 * ‖v‖ := by ring
          _ ≤ M_Φ * (C_M ^ 2 * ‖wW‖ ^ 2) * ‖v‖ :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hgx_sq hMΦ) (norm_nonneg _)
          _ = _ := by ring)
    obtain ⟨vT2, hvT2_ae, hvT2_n⟩ := lp_dom_bound_sb T2 (Wkp.iteratedGradient 1 wW) hMΦ
      (((lsm.precompR (EuclideanSpace ℝ (Fin n))).continuous₂.comp_aestronglyMeasurable₂
        ((hΦ1_cd.continuous.comp_continuousOn
          ((hw_rep_cont wW).mono subset_closure)).aestronglyMeasurable hΩo.measurableSet)
        (Lp.aestronglyMeasurable (Wkp.iteratedGradient 1 wW))))
      ((ae_restrict_mem hΩo.measurableSet).mono fun x _ ↦ by
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
        change ‖deriv Φ (w_rep wW x) • (Wkp.iteratedGradient 1 wW x v)‖ ≤ _
        rw [norm_smul, Real.norm_eq_abs]
        calc |deriv Φ (w_rep wW x)| * ‖Wkp.iteratedGradient 1 wW x v‖
            ≤ M_Φ * (‖Wkp.iteratedGradient 1 wW x‖ * ‖v‖) :=
              mul_le_mul (hΦ1 (w_rep wW x)) ((Wkp.iteratedGradient 1 wW x).le_opNorm v)
                (norm_nonneg _) hMΦ
          _ = M_Φ * ‖Wkp.iteratedGradient 1 wW x‖ * ‖v‖ := by ring)
    have hvT2_n' : ‖vT2‖ ≤ M_Φ * ‖wW‖ :=
      hvT2_n.trans (mul_le_mul_of_nonneg_left (Wkp.norm_iteratedGradient_le 1 wW) hMΦ)
    obtain ⟨gW, hgW_val, hgW_g0, hgW_g1, hgW_le⟩ := wkp2_mk_of_weak_sb (Omega := Omega)
      v₀ v₁ (vT1 + vT2)
      ((h1_weak.congr_ae hv₀_ae.symm).congr_ae_deriv
        (by filter_upwards [hv₁_ae] with x hx; rw [hx]))
      ((hB_weak.congr_ae hv₁_ae.symm).congr_ae_deriv (by
        filter_upwards [Lp.coeFn_add vT1 vT2, hvT1_ae, hvT2_ae] with x h1 h2 h3
        rw [h1, Pi.add_apply, h2, h3]))
    refine ⟨gW, hgW_val ▸ hv₀_ae, hgW_g0 ▸ hv₁_ae, ?_, ?_⟩
    · rw [hgW_g1]
      filter_upwards [Lp.coeFn_add vT1 vT2, hvT1_ae, hvT2_ae] with x h1 h2 h3
      rw [h1, Pi.add_apply, h2, h3]
    · have hadd : ‖vT1 + vT2‖ ≤ M_Φ * C_M ^ 2 * ‖wW‖ ^ 2 * V_s + M_Φ * ‖wW‖ :=
        (norm_add_le vT1 vT2).trans (add_le_add hvT1_n hvT2_n')
      have h1_le : (1 : ℝ) ≤ 1 + ‖wW‖ + ‖wW‖ ^ 2 := by
        linarith [norm_nonneg wW, sq_nonneg ‖wW‖]
      have hw_le : ‖wW‖ ≤ 1 + ‖wW‖ + ‖wW‖ ^ 2 := by linarith [sq_nonneg ‖wW‖]
      have hw2_le : ‖wW‖ ^ 2 ≤ 1 + ‖wW‖ + ‖wW‖ ^ 2 := by linarith [norm_nonneg wW]
      calc ‖gW‖
          ≤ M_Φ * V_s + M_Φ * ‖wW‖ + (M_Φ * C_M ^ 2 * V_s * ‖wW‖ ^ 2 + M_Φ * ‖wW‖) := by
            linarith [hgW_le, hv₀_n, hv₁_n', hadd]
        _ ≤ M_Φ * V_s * (1 + ‖wW‖ + ‖wW‖ ^ 2) +
              (M_Φ + M_Φ) * (1 + ‖wW‖ + ‖wW‖ ^ 2) +
              M_Φ * C_M ^ 2 * V_s * (1 + ‖wW‖ + ‖wW‖ ^ 2) := by
            nlinarith [show 0 ≤ M_Φ * V_s by positivity,
              show 0 ≤ M_Φ * C_M ^ 2 * V_s by positivity]
        _ = (M_Φ * V_s + M_Φ + M_Φ * C_M ^ 2 * V_s + M_Φ) * (1 + ‖wW‖ + ‖wW‖ ^ 2) := by ring
  choose compWkp hcw_val hcw_g0 hcw_g1 hcw_norm using hex_comp
  let C_comp : ℝ := M_Φ * V_s + M_Φ + M_Φ * C_M ^ 2 * V_s + M_Φ
  let C_lip : ℝ :=
    M_Φ * ‖M_hol‖ * V_s +
    M_Φ * C_M * ‖M_hol‖ * V_s + M_Φ * C_M * V_s +
    M_Φ * C_M ^ 2 * ‖M_hol‖ * V_s + 2 * M_Φ * C_M ^ 2 * V_s +
    M_Φ * ‖M_hol‖ + M_Φ
  refine ⟨M_hol, compWkp, C_comp, C_lip, hMhol_cpt, by positivity, by positivity,
    hMhol_ae, fun wW ↦ ?_, hcw_norm, fun wW₁ wW₂ ↦ ?_⟩
  · filter_upwards [hcw_val wW, hw_rep_ae wW] with x h1 h2
    rw [h1, h2]
  · exact compWkp_lip_sb hΩo hΩb hs_top M_hol C_M M_Φ hCM_nn hMΦ Φ hΦ1_cd hΦ2_cd
      hΦ1 hΦ2 hΦ0_lip hΦ1_lip hΦ2_lip G_map hG_sub
      (fun wW ↦ (hex_grad wW).1) (fun wW ↦ (hex_grad wW).2.1)
      w_rep hw_rep_cont hw_rep_diff compWkp hcw_val hcw_g0 hcw_g1 wW₁ wW₂

end SmoothCompWkp

/-! ## Section 3: Morrey `C^{1,α}` Gradient Holder & Smooth Reciprocal Bounds -/

section MorreyGradientHolder

private def ramp_pi_sb {n : ℕ} (i : Fin n) : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
  innerSL ℝ (EuclideanSpace.single i 1)

private lemma ramp_pi_norm_le_sb {n : ℕ} (i : Fin n) :
    ‖ramp_pi_sb i‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
  simpa [ramp_pi_sb, PiLp.norm_single] using
    abs_real_inner_le_norm (EuclideanSpace.single i (1 : ℝ)) v

private def ramp_ri_sb {n : ℕ} (i : Fin n) :
    IteratedGradient (EuclideanSpace ℝ (Fin n)) 1 →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  let dualSymm : (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.toContinuousLinearMap
  let compPi : (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) →L[ℝ]
      (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :=
    ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin n))
      (EuclideanSpace ℝ (Fin n)) ℝ (ramp_pi_sb i)
  dualSymm.comp compPi

private lemma ramp_ri_norm_le_sb {n : ℕ} (i : Fin n) :
    ‖ramp_ri_sb i‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun A ↦ ?_
  rw [one_mul]
  change ‖(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm
    ((ramp_pi_sb i).comp A)‖ ≤ ‖A‖
  rw [LinearIsometryEquiv.norm_map]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right
      (ramp_pi_norm_le_sb i) (norm_nonneg A))

private def ramp_valOp_sb {n : ℕ}
    (Omega : Opens (EuclideanSpace ℝ (Fin n))) (s : ℝ≥0∞) [Fact (1 ≤ s)] (i : Fin n) :
    Wkp volume Omega s 2 →L[ℝ]
      Lp ℝ s (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n)))) :=
  ((ramp_pi_sb i).compLpL s
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n))))).comp
    ((W1p.gradientL (mu := volume) (Omega := Omega) (p := s)).comp
      (Wkp.firstOrderL (mu := volume) (Omega := Omega) (p := s) 1))

private def ramp_gradOp_sb {n : ℕ}
    (Omega : Opens (EuclideanSpace ℝ (Fin n))) (s : ℝ≥0∞) [Fact (1 ≤ s)] (i : Fin n) :
    Wkp volume Omega s 2 →L[ℝ]
      Lp (EuclideanSpace ℝ (Fin n)) s
        (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n)))) :=
  ((ramp_ri_sb i).compLpL s
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n))))).comp
    (Wkp.iteratedGradientL (mu := volume) (Omega := Omega) (p := s) 1)

private lemma ramp_weak_sb {n : ℕ}
    (Omega : Opens (EuclideanSpace ℝ (Fin n))) (s : ℝ≥0∞) [Fact (1 ≤ s)] (i : Fin n)
    (wW : Wkp volume Omega s 2) :
    HasWeakFDerivOn volume Omega
      (ramp_valOp_sb Omega s i wW : EuclideanSpace ℝ (Fin n) → ℝ)
      (fun x ↦ innerSL ℝ (ramp_gradOp_sb Omega s i wW x)) := by
  let pi := ramp_pi_sb i
  let ri := ramp_ri_sb i
  have hG₀_weak : HasWeakFDerivOn volume Omega
      (W1p.gradient (Wkp.firstOrder 1 wW) : EuclideanSpace ℝ (Fin n) → _)
      (Wkp.iteratedGradient 1 wW) := by
    rw [Wkp.gradient_firstOrder_one]
    exact Wkp.hasWeakFDerivOn_iteratedGradient 0 wW
  have hgrad_ae :
      (fun x ↦ innerSL ℝ (ramp_gradOp_sb Omega s i wW x)) =ᵐ[volume.restrict
          (Omega : Set (EuclideanSpace ℝ (Fin n)))]
        fun x ↦ pi.comp (Wkp.iteratedGradient 1 wW x) := by
    filter_upwards [ri.coeFn_compLpL (Wkp.iteratedGradient 1 wW)] with x hx
    have hgop : ramp_gradOp_sb Omega s i wW = ri.compLpL s
        (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n))))
        (Wkp.iteratedGradient 1 wW) := by
      dsimp only [ramp_gradOp_sb, ContinuousLinearMap.comp_apply]
      rw [Wkp.iteratedGradientL_apply]
    rw [hgop, hx]; ext v
    change ⟪(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm
        ((ramp_pi_sb i).comp (Wkp.iteratedGradient 1 wW x)), v⟫_ℝ =
      ramp_pi_sb i (Wkp.iteratedGradient 1 wW x v)
    rw [InnerProductSpace.toDual_symm_apply, ContinuousLinearMap.comp_apply]
  have hvop_ae :
      (ramp_valOp_sb Omega s i wW : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict
          (Omega : Set (EuclideanSpace ℝ (Fin n)))]
        fun x ↦ pi (W1p.gradient (Wkp.firstOrder 1 wW) x) := by
    filter_upwards [pi.coeFn_compLpL (W1p.gradient (Wkp.firstOrder 1 wW))] with x hx
    have hvop : ramp_valOp_sb Omega s i wW = pi.compLpL s
        (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n))))
        (W1p.gradient (Wkp.firstOrder 1 wW)) := by
      dsimp only [ramp_valOp_sb, ContinuousLinearMap.comp_apply]
      rw [W1p.gradientL_apply, Wkp.firstOrderL_apply]
    rw [hvop, hx]
  exact ((hG₀_weak.clm_comp pi).congr_ae hvop_ae.symm).congr_ae_deriv hgrad_ae.symm

private lemma ramp_norm_le_sb {n : ℕ}
    (Omega : Opens (EuclideanSpace ℝ (Fin n))) (s : ℝ≥0∞) [Fact (1 ≤ s)] (i : Fin n)
    (wW : Wkp volume Omega s 2) :
    ‖W1p.mk (ramp_valOp_sb Omega s i wW) (ramp_gradOp_sb Omega s i wW)
      (ramp_weak_sb Omega s i wW)‖ ≤ 2 * ‖wW‖ := by
  have hv_le : ‖ramp_valOp_sb Omega s i wW‖ ≤ ‖wW‖ := by
    have hg0 : ‖W1p.gradient (Wkp.firstOrder 1 wW)‖ ≤ ‖wW‖ := by
      rw [Wkp.gradient_firstOrder_one]
      exact (Wkp.norm_iteratedGradient_le 0 _).trans (Wkp.norm_lowerOrder_le 1 wW)
    have hcomp : ‖(ramp_pi_sb i).compLpL s (volume.restrict
        (Omega : Set (EuclideanSpace ℝ (Fin n))))
        (W1p.gradient (Wkp.firstOrder 1 wW))‖ ≤
        ‖W1p.gradient (Wkp.firstOrder 1 wW)‖ :=
      (((ramp_pi_sb i).compLpL s _).le_opNorm _).trans (by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right
          ((ramp_pi_sb i).norm_compLpL_le.trans (ramp_pi_norm_le_sb i))
          (norm_nonneg (W1p.gradient (Wkp.firstOrder 1 wW))))
    dsimp only [ramp_valOp_sb, ContinuousLinearMap.comp_apply]
    rw [W1p.gradientL_apply, Wkp.firstOrderL_apply]
    exact hcomp.trans hg0
  have hg_le : ‖ramp_gradOp_sb Omega s i wW‖ ≤ ‖wW‖ := by
    have hcomp : ‖(ramp_ri_sb i).compLpL s (volume.restrict
        (Omega : Set (EuclideanSpace ℝ (Fin n))))
        (Wkp.iteratedGradient 1 wW)‖ ≤ ‖Wkp.iteratedGradient 1 wW‖ :=
      (((ramp_ri_sb i).compLpL s _).le_opNorm _).trans (by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right
          ((ramp_ri_sb i).norm_compLpL_le.trans (ramp_ri_norm_le_sb i))
          (norm_nonneg (Wkp.iteratedGradient 1 wW)))
    dsimp only [ramp_gradOp_sb, ContinuousLinearMap.comp_apply]
    rw [Wkp.iteratedGradientL_apply]
    exact hcomp.trans (Wkp.norm_iteratedGradient_le 1 wW)
  have hsum := W1p.norm_le_norm_value_add_norm_gradient
    (W1p.mk (ramp_valOp_sb Omega s i wW) (ramp_gradOp_sb Omega s i wW)
      (ramp_weak_sb Omega s i wW))
  rw [W1p.value_mk, W1p.gradient_mk] at hsum
  linarith

private def rampCLM_sb {n : ℕ}
    (Omega : Opens (EuclideanSpace ℝ (Fin n))) (s : ℝ≥0∞) [Fact (1 ≤ s)] (i : Fin n) :
    Wkp volume Omega s 2 →L[ℝ] W1p volume Omega s :=
  LinearMap.mkContinuous
    { toFun := fun wW ↦ W1p.mk (ramp_valOp_sb Omega s i wW)
        (ramp_gradOp_sb Omega s i wW) (ramp_weak_sb Omega s i wW)
      map_add' := fun u v ↦ by
        apply W1p.ext
        · simp only [W1p.value_mk]
          rw [map_add, ← W1p.valueL_apply, map_add, W1p.valueL_apply, W1p.valueL_apply,
            W1p.value_mk, W1p.value_mk]
        · simp only [W1p.gradient_mk, W1p.gradient_add, map_add]
      map_smul' := fun c u ↦ by
        apply W1p.ext
        · simp only [W1p.value_mk, RingHom.id_apply]
          rw [map_smul, ← W1p.valueL_apply, map_smul, W1p.valueL_apply, W1p.value_mk]
        · simp only [W1p.gradient_mk, RingHom.id_apply]
          rw [map_smul, ← W1p.gradientL_apply, map_smul, W1p.gradientL_apply,
            W1p.gradient_mk] }
    2 (ramp_norm_le_sb Omega s i)

private lemma rampCLM_opNorm_le_sb {n : ℕ}
    (Omega : Opens (EuclideanSpace ℝ (Fin n))) (s : ℝ≥0∞) [Fact (1 ≤ s)] (i : Fin n) :
    ‖rampCLM_sb Omega s i‖ ≤ 2 :=
  LinearMap.mkContinuous_norm_le _ zero_le_two (ramp_norm_le_sb Omega s i)

private lemma rampCLM_value_ae_sb {n : ℕ}
    (Omega : Opens (EuclideanSpace ℝ (Fin n))) (s : ℝ≥0∞) [Fact (1 ≤ s)] (i : Fin n)
    (wW : Wkp volume Omega s 2) :
    (W1p.value (rampCLM_sb Omega s i wW) : EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n)))]
      fun x ↦ Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 wW) x i := by
  have hv : W1p.value (rampCLM_sb Omega s i wW) = ramp_valOp_sb Omega s i wW :=
    W1p.value_mk _ _ _
  rw [hv, ramp_valOp_sb, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    Wkp.firstOrderL_apply, W1p.gradientL_apply, Wkp.gradient_firstOrder_one]
  filter_upwards [(ramp_pi_sb i).coeFn_compLpL
    (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 wW))] with x hx
  rw [hx]; simp [ramp_pi_sb, EuclideanSpace.inner_single_left]

private lemma ramp_w1p_morrey_sb
    {n : ℕ} (hn : 0 < n) {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hΩc : Convex ℝ Ω)
    {s : ℝ≥0∞} [Fact (1 ≤ s)] (hs : (n : ℝ≥0∞) < s) (hs_top : s ≠ ⊤) :
    ∃ (αM : ℝ≥0) (M₁ : W1p volume ⟨Ω, hΩo⟩ s →L[ℝ] HolderSpace αM (closure Ω) ℝ),
      0 < αM ∧ αM < 1 ∧
      ∀ u, ∀ᵐ x ∂volume, ∀ hx : x ∈ Ω,
        M₁ u ⟨x, subset_closure hx⟩ = W1p.value u x := by
  obtain ⟨p, rfl⟩ : ∃ p : ℝ≥0, (p : ℝ≥0∞) = s := ⟨s.toNNReal, ENNReal.coe_toNNReal hs_top⟩
  let e := euclideanSplitEquiv hn
  let Ω' : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1)))) := e '' Ω
  have hΩ'o : IsOpen Ω' := e.toHomeomorph.isOpenMap Ω hΩo
  have hΩ'b : Bornology.IsBounded Ω' := e.isometry.lipschitzWith.isBounded_image hΩb
  obtain ⟨L, hΩ'L⟩ := hΩc.exists_isLipschitzDomainWith_image_of_isBounded hΩo hΩb
    e.toAffineIsometryEquiv
  let Omega : Opens (EuclideanSpace ℝ (Fin n)) := ⟨Ω, hΩo⟩
  let Omega' : Opens (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1)))) := ⟨Ω', hΩ'o⟩
  have hpre : (Omega : Set (EuclideanSpace ℝ (Fin n))) = e ⁻¹' (Omega' : Set _) := by
    ext x; simp [Omega, Omega', Ω', e]
  have hfin_eq :
      Module.finrank ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1)))) = n := by
    rw [e.toLinearEquiv.finrank_eq.symm, finrank_euclideanSpace_fin]
  have hp_gt :
      (Module.finrank ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1)))) : ℝ≥0) < p := by
    rw [hfin_eq]; exact ENNReal.coe_lt_coe.mp (by simpa using hs)
  obtain ⟨M', hM'⟩ := W1p.exists_morreyEmbeddingL_of_isLipschitzDomainWith (Ω := Omega')
    (p := p) hp_gt hΩ'L hΩ'b
  have hcl_eq : closure Ω' = e '' closure Ω := (e.toHomeomorph.image_closure Ω).symm
  let ι : closure Ω → closure Ω' := fun x ↦ ⟨e x.1, hcl_eq ▸ mem_image_of_mem e x.2⟩
  have hι_lip : LipschitzWith 1 ι := LipschitzWith.of_dist_le_mul fun x y ↦ by
    simpa only [ι, NNReal.coe_one, one_mul, Subtype.dist_eq] using (e.dist_map x.1 y.1).le
  let trCLM : W1p volume Omega (p : ℝ≥0∞) →L[ℝ] W1p volume Omega' (p : ℝ≥0∞) :=
    (wkpCompLIE (p := (p : ℝ≥0∞)) e hpre 1).symm.toLinearIsometry.toContinuousLinearMap
  let αM : ℝ≥0 :=
    1 - (Module.finrank ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1)))) : ℝ≥0) / p
  have hα_pos : 0 < αM := tsub_pos_of_lt ((div_lt_one (lt_of_le_of_lt zero_le hp_gt)).2 hp_gt)
  have hα_lt1 : αM < 1 := by
    have hdiv_pos : 0 <
        (Module.finrank ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1)))) : ℝ≥0) / p := by
      rw [hfin_eq]; exact div_pos (Nat.cast_pos.mpr hn) (lt_of_le_of_lt zero_le hp_gt)
    exact tsub_lt_self zero_lt_one hdiv_pos
  let M₁ : W1p volume Omega (p : ℝ≥0∞) →L[ℝ] HolderSpace αM (closure Ω) ℝ :=
    (HolderSpace.compLipschitzL ι hι_lip).comp (M'.comp trCLM)
  refine ⟨αM, M₁, hα_pos, hα_lt1, fun u ↦ ?_⟩
  have h1 := e.measurePreserving.quasiMeasurePreserving.ae (hM' (trCLM u))
  have h2 := (measurePreserving_restrict_of_lie e hpre).quasiMeasurePreserving.ae_eq_comp
    (value_wkpCompLIE_symm_ae (p := (p : ℝ≥0∞)) e hpre 1 u)
  filter_upwards [h1, (ae_restrict_iff' hΩo.measurableSet).mp h2] with x hx1 hx2 hxΩ
  have hx2' : W1p.value (trCLM u) (e x) = W1p.value u x := by
    have htr : trCLM u = (wkpCompLIE (p := (p : ℝ≥0∞)) e hpre 1).symm u := rfl
    have hval := hx2 hxΩ
    simp only [Function.comp_apply, e.symm_apply_apply] at hval
    have hv1 : Wkp.value 1 ((wkpCompLIE (p := (p : ℝ≥0∞)) e hpre 1).symm u) =
        W1p.value (trCLM u) := by rw [Wkp.value_one, htr]
    have hv2 : Wkp.value 1 (u : Wkp volume Omega (p : ℝ≥0∞) 1) = W1p.value u :=
      Wkp.value_one (u : Wkp volume Omega (p : ℝ≥0∞) 1)
    rwa [hv1, hv2] at hval
  simpa only [M₁, ContinuousLinearMap.comp_apply, HolderSpace.compLipschitzL_apply, ι] using
    (hx1 (mem_image_of_mem e hxΩ)).trans hx2'

/-- **Linear `C^{1,αM}` Morrey gradient representative on `closure Ω` for `W^{2,s}(Ω)` (`s > n`)**,
exposing both the `C⁰` bound `C_M * ‖wW‖` and the `αM`-Hölder bound `K_M * ‖wW‖` (`0 < αM < 1`). -/
theorem exists_wkp2_gradMorrey_holder_sb
    {n : ℕ} (hn : 0 < n) {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hΩc : Convex ℝ Ω)
    {s : ℝ≥0∞} [Fact (1 ≤ s)] (hs : (n : ℝ≥0∞) < s) (hs_top : s ≠ ⊤) :
    ∃ (αM : ℝ≥0) (C_M K_M : ℝ) (G_map : Wkp volume ⟨Ω, hΩo⟩ s 2 →
        EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)),
      0 < αM ∧ αM < 1 ∧ 0 ≤ C_M ∧ 0 ≤ K_M ∧
      (∀ wW₁ wW₂, ∀ x ∈ closure Ω,
        G_map (wW₁ - wW₂) x = G_map wW₁ x - G_map wW₂ x) ∧
      ∀ wW : Wkp volume ⟨Ω, hΩo⟩ s 2,
        ContinuousOn (G_map wW) (closure Ω) ∧
        (∀ x ∈ closure Ω, ‖G_map wW x‖ ≤ C_M * ‖wW‖) ∧
        (∀ x ∈ closure Ω, ∀ y ∈ closure Ω,
          ‖G_map wW x - G_map wW y‖ ≤ K_M * ‖wW‖ * dist x y ^ (αM : ℝ)) ∧
        (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 wW) : EuclideanSpace ℝ (Fin n) → _)
          =ᵐ[volume.restrict Ω] G_map wW := by
  let Omega : Opens (EuclideanSpace ℝ (Fin n)) := ⟨Ω, hΩo⟩
  obtain ⟨αM, M₁, hα_pos, hα_lt1, hM₁⟩ :=
    ramp_w1p_morrey_sb hn hΩo hΩb hΩc hs hs_top
  let coordCLM := rampCLM_sb Omega s
  set C_grad : ℝ := 2 * ‖M₁‖
  set C_M : ℝ := Real.sqrt (n : ℝ) * C_grad
  let G_map : Wkp volume Omega s 2 →
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun wW x ↦ WithLp.toLp 2 fun i : Fin n ↦
      Function.extend Subtype.val
        (fun y : closure Ω ↦ M₁ (coordCLM i wW) y) (fun _ ↦ (0 : ℝ)) x
  have hG_eq : ∀ wW i (x : EuclideanSpace ℝ (Fin n)) (hx : x ∈ closure Ω),
      G_map wW x i = M₁ (coordCLM i wW) ⟨x, hx⟩ := fun wW i x hx ↦ by
    change Function.extend Subtype.val
      (fun y : closure Ω ↦ M₁ (coordCLM i wW) y) (fun _ ↦ (0 : ℝ)) x = _
    exact Subtype.val_injective.extend_apply _ (fun _ ↦ (0 : ℝ)) ⟨x, hx⟩
  refine ⟨αM, C_M, C_M, G_map, hα_pos, hα_lt1, by positivity, by positivity,
    fun wW₁ wW₂ x hx ↦ ?_, fun wW ↦ ?_⟩
  · ext i
    simp only [PiLp.sub_apply, hG_eq _ i x hx, map_sub, HolderSpace.sub_apply]
  · have hcomp_le : ∀ i : Fin n, ‖M₁ (coordCLM i wW)‖ ≤ C_grad * ‖wW‖ := fun i ↦ by
      have hc_le : ‖coordCLM i wW‖ ≤ 2 * ‖wW‖ :=
        ((coordCLM i).le_opNorm wW).trans
          (mul_le_mul_of_nonneg_right (rampCLM_opNorm_le_sb Omega s i) (norm_nonneg wW))
      calc ‖M₁ (coordCLM i wW)‖ ≤ ‖M₁‖ * ‖coordCLM i wW‖ := M₁.le_opNorm _
        _ ≤ ‖M₁‖ * (2 * ‖wW‖) := mul_le_mul_of_nonneg_left hc_le (norm_nonneg M₁)
        _ = C_grad * ‖wW‖ := by dsimp only [C_grad]; ring
    have hg_cont : ContinuousOn (G_map wW) (closure Ω) := by
      rw [continuousOn_iff_continuous_domRestrict]
      refine (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
      convert (M₁ (coordCLM i wW)).continuous using 1
      ext x; exact hG_eq wW i x.1 x.2
    have hg_bnd : ∀ x ∈ closure Ω, ‖G_map wW x‖ ≤ C_M * ‖wW‖ := fun x hx ↦ by
      have hsq : ‖G_map wW x‖ ^ 2 ≤ (n : ℝ) * (C_grad * ‖wW‖) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        refine (Finset.sum_le_sum (g := fun _ ↦ (C_grad * ‖wW‖) ^ 2) fun i _ ↦ ?_).trans_eq
          (by simp)
        refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
        simpa only [hG_eq wW i x hx] using
          ((M₁ (coordCLM i wW)).norm_apply_le ⟨x, hx⟩).trans (hcomp_le i)
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [mul_pow, show C_M ^ 2 = (n : ℝ) * C_grad ^ 2 by
        dsimp only [C_M]; rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]]
      linarith
    have hg_hol : ∀ x ∈ closure Ω, ∀ y ∈ closure Ω,
        ‖G_map wW x - G_map wW y‖ ≤ C_M * ‖wW‖ * dist x y ^ (αM : ℝ) := fun x hx y hy ↦ by
      have hsq : ‖G_map wW x - G_map wW y‖ ^ 2 ≤
          (n : ℝ) * (C_grad * ‖wW‖ * dist x y ^ (αM : ℝ)) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        refine (Finset.sum_le_sum (g := fun _ ↦ (C_grad * ‖wW‖ * dist x y ^ (αM : ℝ)) ^ 2)
          fun i _ ↦ ?_).trans_eq (by simp)
        refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
        rw [PiLp.sub_apply, hG_eq wW i x hx, hG_eq wW i y hy]
        have hd := (M₁ (coordCLM i wW)).holderWith_nnnorm.dist_le ⟨x, hx⟩ ⟨y, hy⟩
        rw [Real.dist_eq, Subtype.dist_eq, coe_nnNorm] at hd
        calc |M₁ (coordCLM i wW) ⟨x, hx⟩ - M₁ (coordCLM i wW) ⟨y, hy⟩|
            ≤ ‖M₁ (coordCLM i wW)‖ * dist x y ^ (αM : ℝ) := hd
          _ ≤ (C_grad * ‖wW‖) * dist x y ^ (αM : ℝ) :=
              mul_le_mul_of_nonneg_right (hcomp_le i) (Real.rpow_nonneg dist_nonneg _)
          _ = C_grad * ‖wW‖ * dist x y ^ (αM : ℝ) := by ring
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [mul_pow, mul_pow, show C_M ^ 2 = (n : ℝ) * C_grad ^ 2 by
        dsimp only [C_M]; rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]]
      linarith
    have hg_ae : (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 wW) : EuclideanSpace ℝ (Fin n) → _)
        =ᵐ[volume.restrict Ω] G_map wW := by
      have hall : ∀ᵐ x ∂volume.restrict Ω, ∀ i : Fin n,
          Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 wW) x i = G_map wW x i := by
        rw [ae_all_iff]; intro i
        filter_upwards [(ae_restrict_iff' hΩo.measurableSet).mpr
            ((hM₁ (coordCLM i wW)).mono fun x hx hxΩ ↦
              (hG_eq wW i x (subset_closure hxΩ)).trans (hx hxΩ)),
          rampCLM_value_ae_sb Omega s i wW] with x hx1 hx2
        exact hx2.symm.trans hx1.symm
      filter_upwards [hall] with x hx; ext i; exact hx i
    exact ⟨hg_cont, hg_bnd, hg_hol, hg_ae⟩

/-- **Uniform `LocalCkHolder 1 αM` bound for smooth positive reciprocals `(w x)⁻¹`**:
for any `w ∈ C^∞(ℝⁿ)` with `[c_w, C_w]` pointwise bounds and `W^{2,s}(Ω)` representative norm
`≤ R_w`, the reciprocal `g = w⁻¹` satisfies `LocalCkHolder 1 αM B_g K_g1 g Ω` with uniform
constants depending only on `(Ω, s, c_w, C_w, R_w)`. -/
theorem exists_inv_localCkHolder_sb
    {n : ℕ} (hn : 0 < n) {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hΩc : Convex ℝ Ω)
    {s : ℝ≥0∞} [Fact (1 ≤ s)] (hs : (n : ℝ≥0∞) < s) (hs_top : s ≠ ⊤)
    {c_w C_w R_w : ℝ} (hcw : 0 < c_w) (hcC : c_w ≤ C_w) (hRw : 0 ≤ R_w) :
    ∃ (αM B_g K_g1 : ℝ≥0), 0 < αM ∧ αM < 1 ∧
      ∀ (wW : Wkp volume ⟨Ω, hΩo⟩ s 2) (w : EuclideanSpace ℝ (Fin n) → ℝ),
        ContDiff ℝ ∞ w →
        ‖wW‖ ≤ R_w →
        (∀ x ∈ closure Ω, c_w ≤ w x ∧ w x ≤ C_w) →
        (Wkp.value 2 wW : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict Ω] w →
        LocalCkHolder 1 αM B_g K_g1 (fun x ↦ (w x)⁻¹) Ω := by
  obtain ⟨αM, C_M, K_M, G_map, hα, hα1, hCM_nn, hKM_nn, -, hex_grad⟩ :=
    exists_wkp2_gradMorrey_holder_sb hn hΩo hΩb hΩc hs hs_top
  let D : ℝ := Metric.diam Ω
  have hD_nn : 0 ≤ D := Metric.diam_nonneg
  let L_inv2 : ℝ := 2 * c_w⁻¹ ^ 3 * (C_M * R_w)
  let B_w : ℝ := C_M * R_w
  let B_g_r : ℝ := max (1 / c_w) (c_w⁻¹ ^ 2 * B_w)
  let K_g_r : ℝ := c_w⁻¹ ^ 2 * (K_M * R_w) + L_inv2 * D ^ (1 - (αM : ℝ)) * B_w
  refine ⟨αM, B_g_r.toNNReal, K_g_r.toNNReal, hα, hα1,
    fun wW w hw_cd hwW_norm hw_bnd hw_ae ↦ ?_⟩
  have hCw_pos : 0 < C_w := hcw.trans_le hcC
  have hw_pos : ∀ x ∈ Ω, 0 < w x := fun x hx ↦ hcw.trans_le (hw_bnd x (subset_closure hx)).1
  have hg_cd : ContDiffOn ℝ 1 (fun x ↦ (w x)⁻¹) Ω := fun x hx ↦
    ((hw_cd.contDiffAt.inv (hw_pos x hx).ne').of_le (by simp)).contDiffWithinAt
  obtain ⟨hg_cont, hg_bnd, hg_hol, hg_ae⟩ := hex_grad wW
  have hG_eq_grad : ∀ x ∈ closure Ω, G_map wW x = ∇ w x := fun x hx ↦ by
    have hval1 :
        (Wkp.value 1 (Wkp.lowerOrder 1 wW) : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict Ω]
          w := by
      rw [Wkp.value_one, Wkp.value_lowerOrder_one]; exact hw_ae
    have hae2 := Wkp.iteratedGradient_ae_eq_of_contDiffOn (mu := volume) (Omega := ⟨Ω, hΩo⟩)
      (p := s) 0 (Wkp.lowerOrder 1 wW)
      ((hw_cd.of_le (by norm_num)).contDiffOn (s := Ω)) hval1
    have hae_on : ∀ᵐ y ∂volume, ∀ hy : y ∈ Ω, G_map wW y = ∇ w y := by
      filter_upwards [(ae_restrict_iff' hΩo.measurableSet).1 (hg_ae.symm.trans hae2)]
        with y hy hyΩ
      simpa [iteratedGradientChain_zero] using hy hyΩ
    have hgrad_c : Continuous (∇ w) := ((hw_cd.gradient_right (m := 0) (by norm_num)).continuous)
    exact congrFun (hΩo.ext_closure_of_ae_eq (continuousOn_iff_continuous_domRestrict.1 hg_cont)
      (continuousOn_iff_continuous_domRestrict.1 hgrad_c.continuousOn) hae_on) ⟨x, hx⟩
  have hgrad_w_bnd : ∀ x ∈ closure Ω, ‖∇ w x‖ ≤ B_w := fun x hx ↦ by
    rw [← hG_eq_grad x hx]
    exact (hg_bnd x hx).trans (mul_le_mul_of_nonneg_left hwW_norm hCM_nn)
  have hgrad_w_hol : ∀ x ∈ closure Ω, ∀ y ∈ closure Ω,
      ‖∇ w x - ∇ w y‖ ≤ K_M * R_w * dist x y ^ (αM : ℝ) := fun x hx y hy ↦ by
    rw [← hG_eq_grad x hx, ← hG_eq_grad y hy]
    exact (hg_hol x hx y hy).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hwW_norm hKM_nn)
        (Real.rpow_nonneg dist_nonneg _))
  have hinv_grad : ∀ x ∈ closure Ω, ∇ (fun y ↦ (w y)⁻¹) x = -((w x)⁻¹ ^ 2) • ∇ w x :=
    fun x hx ↦ by
      have hpos : w x ≠ 0 := (hcw.trans_le (hw_bnd x hx).1).ne'
      have hfd : fderiv ℝ (fun y ↦ (w y)⁻¹) x = -((w x)⁻¹ ^ 2) • fderiv ℝ w x := by
        have hd : fderiv ℝ (fun y ↦ (w y)⁻¹) x =
            ContinuousLinearMap.toSpanSingleton ℝ (-(w x ^ 2)⁻¹) ∘SL fderiv ℝ w x :=
          ((hasFDerivAt_inv hpos).comp x
            ((hw_cd.differentiable (by simp)).differentiableAt (x := x)).hasFDerivAt).fderiv
        rw [hd]; ext v
        simp [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
          inv_pow, smul_eq_mul]
        ring
      simp only [gradient, hfd, map_smul]
  have hfderiv_g_norm : ∀ x ∈ Ω, ‖fderiv ℝ (fun y ↦ (w y)⁻¹) x‖ = ‖∇ (fun y ↦ (w y)⁻¹) x‖ :=
    fun x hx ↦ by
      have hfd : fderiv ℝ (fun y ↦ (w y)⁻¹) x = innerSL ℝ (∇ (fun y ↦ (w y)⁻¹) x) := by
        ext v; simp [gradient, InnerProductSpace.toDual_symm_apply]
      rw [hfd, innerSL_apply_norm]
  have hB_g_nn : 0 ≤ B_g_r := le_trans (by positivity) (le_max_left _ _)
  have hK_g_nn : 0 ≤ K_g_r := by positivity
  refine ⟨hg_cd, fun r hr x hx ↦ ?_, ?_⟩
  · have hxc := subset_closure hx
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hr with rfl | rfl
    · rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.2 (hw_pos x hx).le)]
      have h1 : (w x)⁻¹ ≤ 1 / c_w := by
        simpa [one_div] using inv_anti₀ hcw (hw_bnd x hxc).1
      exact h1.trans ((le_max_left _ _).trans (Real.le_coe_toNNReal B_g_r))
    · rw [norm_iteratedFDeriv_one, hfderiv_g_norm x hx, hinv_grad x hxc, norm_smul,
        Real.norm_eq_abs, abs_neg, abs_pow, abs_of_nonneg (inv_nonneg.2 (hw_pos x hx).le)]
      have hinv_le : (w x)⁻¹ ≤ c_w⁻¹ := inv_anti₀ hcw (hw_bnd x hxc).1
      have h2 : (w x)⁻¹ ^ 2 * ‖∇ w x‖ ≤ c_w⁻¹ ^ 2 * B_w :=
        mul_le_mul (pow_le_pow_left₀ (inv_nonneg.2 (hw_pos x hx).le) hinv_le 2)
          (hgrad_w_bnd x hxc) (norm_nonneg _) (by positivity)
      exact h2.trans ((le_max_right _ _).trans (Real.le_coe_toNNReal B_g_r))
  · refine HolderOnWith.of_dist_le fun x hx y hy ↦ ?_
    have hxc := subset_closure hx
    have hyc := subset_closure hy
    have hnorm_le : dist (iteratedFDeriv ℝ 1 (fun t ↦ (w t)⁻¹) x)
        (iteratedFDeriv ℝ 1 (fun t ↦ (w t)⁻¹) y) ≤
        ‖∇ (fun t ↦ (w t)⁻¹) x - ∇ (fun t ↦ (w t)⁻¹) y‖ := by
      rw [dist_eq_norm]
      refine ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _) fun v ↦ ?_
      change |iteratedFDeriv ℝ 1 (fun t ↦ (w t)⁻¹) x v -
          iteratedFDeriv ℝ 1 (fun t ↦ (w t)⁻¹) y v| ≤ _
      simp only [iteratedFDeriv_one_apply, Fin.prod_univ_one]
      have hsub : fderiv ℝ (fun t ↦ (w t)⁻¹) x (v 0) - fderiv ℝ (fun t ↦ (w t)⁻¹) y (v 0) =
          ⟪∇ (fun t ↦ (w t)⁻¹) x - ∇ (fun t ↦ (w t)⁻¹) y, v 0⟫_ℝ := by
        simp only [gradient, inner_sub_left, InnerProductSpace.toDual_symm_apply]
      rw [hsub]
      exact abs_real_inner_le_norm _ _
    have hinv2_lip : |(w x)⁻¹ ^ 2 - (w y)⁻¹ ^ 2| ≤ L_inv2 * dist x y := by
      have hwa : 0 < w x := hw_pos x hx
      have hwb : 0 < w y := hw_pos y hy
      have h_alg : (w x)⁻¹ ^ 2 - (w y)⁻¹ ^ 2 =
          (w x)⁻¹ ^ 2 * (w y)⁻¹ ^ 2 * (w y + w x) * (w y - w x) := by
        field_simp [hwa.ne', hwb.ne']; ring
      have hw_lip : |w y - w x| ≤ (C_M * R_w) * dist x y := by
        have hbnd : ∀ z ∈ closure Ω, ‖fderiv ℝ w z‖ ≤ C_M * R_w := fun z hz ↦ by
          have hfd : fderiv ℝ w z = innerSL ℝ (∇ w z) := by
            ext u; simp [gradient, InnerProductSpace.toDual_symm_apply]
          rw [hfd, innerSL_apply_norm]
          exact hgrad_w_bnd z hz
        have heq := hΩc.norm_image_sub_le_of_norm_fderiv_le
          (fun z _ ↦ ((hw_cd.differentiable (by simp)).differentiableAt))
          (fun z hz ↦ hbnd z (subset_closure hz)) hy hx
        simpa only [Real.norm_eq_abs, dist_eq_norm, norm_sub_rev, abs_sub_comm] using heq
      rw [h_alg, abs_mul, abs_mul, abs_mul,
        abs_of_nonneg (pow_nonneg (inv_nonneg.2 hwa.le) 2),
        abs_of_nonneg (pow_nonneg (inv_nonneg.2 hwb.le) 2),
        abs_of_nonneg (add_pos hwb hwa).le]
      have h1 : (w x)⁻¹ ≤ c_w⁻¹ := inv_anti₀ hcw (hw_bnd x hxc).1
      have h2 : (w y)⁻¹ ≤ c_w⁻¹ := inv_anti₀ hcw (hw_bnd y hyc).1
      have hsum : (w x)⁻¹ ^ 2 * (w y)⁻¹ ^ 2 * (w y + w x) ≤ 2 * c_w⁻¹ ^ 3 := by
        have h_eq : (w x)⁻¹ ^ 2 * (w y)⁻¹ ^ 2 * (w y + w x) =
            (w x)⁻¹ ^ 2 * (w y)⁻¹ + (w x)⁻¹ * (w y)⁻¹ ^ 2 := by
          field_simp [hwa.ne', hwb.ne']
        rw [h_eq]
        have p1 : (w x)⁻¹ ^ 2 * (w y)⁻¹ ≤ c_w⁻¹ ^ 3 :=
          (mul_le_mul (pow_le_pow_left₀ (inv_nonneg.2 hwa.le) h1 2) h2
            (inv_nonneg.2 hwb.le) (by positivity)).trans_eq (by ring)
        have p2 : (w x)⁻¹ * (w y)⁻¹ ^ 2 ≤ c_w⁻¹ ^ 3 :=
          (mul_le_mul h1 (pow_le_pow_left₀ (inv_nonneg.2 hwb.le) h2 2)
            (pow_nonneg (inv_nonneg.2 hwb.le) 2) (by positivity)).trans_eq (by ring)
        linarith
      calc (w x)⁻¹ ^ 2 * (w y)⁻¹ ^ 2 * (w y + w x) * |w y - w x|
          ≤ (2 * c_w⁻¹ ^ 3) * ((C_M * R_w) * dist x y) :=
            mul_le_mul hsum hw_lip (abs_nonneg _) (by positivity)
        _ = L_inv2 * dist x y := by dsimp only [L_inv2]; ring
    have hdist_le_diam : dist x y ≤ D := by
      rcases eq_or_ne x y with rfl | _
      · simpa using hD_nn
      · exact Metric.dist_le_diam_of_mem hΩb hx hy
    have hdist_rpow : dist x y ≤ D ^ (1 - (αM : ℝ)) * dist x y ^ (αM : ℝ) := by
      rcases eq_or_ne (dist x y) 0 with hd0 | hd0
      · rw [hd0, Real.zero_rpow (NNReal.coe_ne_zero.mpr hα.ne'), mul_zero]
      · have hd_pos : 0 < dist x y := lt_of_le_of_ne dist_nonneg (Ne.symm hd0)
        have hd_pow : dist x y = dist x y ^ (1 - (αM : ℝ)) * dist x y ^ (αM : ℝ) := by
          rw [← Real.rpow_add hd_pos]; simp
        conv_lhs => rw [hd_pow]
        refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg dist_nonneg _)
        exact Real.rpow_le_rpow dist_nonneg hdist_le_diam (sub_nonneg.2 hα1.le)
    have hgrad_split :
        ∇ (fun t ↦ (w t)⁻¹) x - ∇ (fun t ↦ (w t)⁻¹) y =
          -((w x)⁻¹ ^ 2) • (∇ w x - ∇ w y) -
            ((w x)⁻¹ ^ 2 - (w y)⁻¹ ^ 2) • ∇ w y := by
      rw [hinv_grad x hxc, hinv_grad y hyc]
      simp only [smul_sub, sub_smul, neg_smul]
      abel
    have hgrad_diff :
        ‖∇ (fun t ↦ (w t)⁻¹) x - ∇ (fun t ↦ (w t)⁻¹) y‖ ≤
          K_g_r * dist x y ^ (αM : ℝ) := by
      rw [hgrad_split]
      have ht1 : ‖-((w x)⁻¹ ^ 2) • (∇ w x - ∇ w y)‖ ≤
          c_w⁻¹ ^ 2 * (K_M * R_w) * dist x y ^ (αM : ℝ) := by
        rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_pow,
          abs_of_nonneg (inv_nonneg.2 (hw_pos x hx).le)]
        calc (w x)⁻¹ ^ 2 * ‖∇ w x - ∇ w y‖
            ≤ c_w⁻¹ ^ 2 * (K_M * R_w * dist x y ^ (αM : ℝ)) :=
              mul_le_mul (pow_le_pow_left₀ (inv_nonneg.2 (hw_pos x hx).le)
                (inv_anti₀ hcw (hw_bnd x hxc).1) 2)
                (hgrad_w_hol x hxc y hyc) (norm_nonneg _) (by positivity)
          _ = c_w⁻¹ ^ 2 * (K_M * R_w) * dist x y ^ (αM : ℝ) := by ring
      have ht2 : ‖((w x)⁻¹ ^ 2 - (w y)⁻¹ ^ 2) • ∇ w y‖ ≤
          L_inv2 * D ^ (1 - (αM : ℝ)) * B_w * dist x y ^ (αM : ℝ) := by
        rw [norm_smul, Real.norm_eq_abs]
        calc |(w x)⁻¹ ^ 2 - (w y)⁻¹ ^ 2| * ‖∇ w y‖
            ≤ (L_inv2 * dist x y) * B_w :=
              mul_le_mul hinv2_lip (hgrad_w_bnd y hyc) (norm_nonneg _) (by positivity)
          _ ≤ (L_inv2 * (D ^ (1 - (αM : ℝ)) * dist x y ^ (αM : ℝ))) * B_w :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hdist_rpow (by positivity)) (by positivity)
          _ = L_inv2 * D ^ (1 - (αM : ℝ)) * B_w * dist x y ^ (αM : ℝ) := by ring
      calc ‖-((w x)⁻¹ ^ 2) • (∇ w x - ∇ w y) - ((w x)⁻¹ ^ 2 - (w y)⁻¹ ^ 2) • ∇ w y‖
          ≤ ‖-((w x)⁻¹ ^ 2) • (∇ w x - ∇ w y)‖ + ‖((w x)⁻¹ ^ 2 - (w y)⁻¹ ^ 2) • ∇ w y‖ :=
            norm_sub_le _ _
        _ ≤ _ := by dsimp only [K_g_r]; linarith
    calc dist (iteratedFDeriv ℝ 1 (fun t ↦ (w t)⁻¹) x)
          (iteratedFDeriv ℝ 1 (fun t ↦ (w t)⁻¹) y)
        ≤ ‖∇ (fun t ↦ (w t)⁻¹) x - ∇ (fun t ↦ (w t)⁻¹) y‖ := hnorm_le
      _ ≤ K_g_r * dist x y ^ (αM : ℝ) := hgrad_diff
      _ ≤ (K_g_r.toNNReal : ℝ) * dist x y ^ (αM : ℝ) :=
          mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal _)
            (Real.rpow_nonneg dist_nonneg _)

end MorreyGradientHolder

end TauCeti.PDE

end
