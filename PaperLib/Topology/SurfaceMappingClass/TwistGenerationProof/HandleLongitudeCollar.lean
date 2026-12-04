module

public import PaperLib.Topology.SurfaceMappingClass.TwistGenerationProof.HandleDiskStraightening
public import PaperLib.Topology.SurfaceMappingClass.TwistGenerationProof.HandleSurfaceCurves

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Longitude Annular Collars and Finite Lickorish Generator Set on `HandleSurface g`

Constructs an explicit admissible annular collar `TopologicalSpace.handleLongitudeCollar g j`
centered on each canonical longitude curve `TopologicalSpace.handleLongitudeCurve g j` of
`TopologicalSpace.HandleSurface g`, proves its collar admissibility, core identity, and
disjointness from all other seam curves, and defines the finite Lickorish Dehn-twist generator set
`TopologicalSpace.handleLickorishTwists g`.

## Main declarations

- `TopologicalSpace.handleLongitudeCollar`
- `TopologicalSpace.isAnnularCollar_handleLongitudeCollar`
- `TopologicalSpace.handleLongitudeCollar_core`
- `TopologicalSpace.disjoint_range_handleLongitudeCollar_handleSeamCurve`
- `TopologicalSpace.handleLickorishTwists`
- `TopologicalSpace.handleLickorishTwists_subset_dehnTwistGeneratorSet`
- `TopologicalSpace.handleSeamAndBraidTwists_subset_handleLickorishTwists`
- `TopologicalSpace.mk_longitudeTwist_mem_handleLickorishTwists`
-/

public section

noncomputable section

open Complex Filter Metric Set Topology
open scoped unitInterval

namespace TopologicalSpace

section LongitudeCollar

/-- Angular coordinate `θ(s) = (s - 1/2) / 2 ∈ [-1/4, 1/4]` for the longitude collar strip. -/
private def lonTheta (s : I) : ℝ := ((s : ℝ) - 1 / 2) / 2

private lemma abs_lonTheta_le (s : I) : |lonTheta s| ≤ 1 / 4 := by
  rw [lonTheta, abs_le]
  constructor <;> linarith [s.2.1, s.2.2]

private lemma lonTheta_mem_Icc_pi_div_two (s : I) :
    lonTheta s ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
  have h := abs_le.mp (abs_lonTheta_le s)
  have hpi : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
  exact ⟨by linarith, by linarith⟩

private lemma cos_lonTheta_pos (s : I) : 0 < Real.cos (lonTheta s) := by
  have h := abs_le.mp (abs_lonTheta_le s)
  have hpi : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
  exact Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩

private lemma cos_lonTheta_le_one (s : I) : Real.cos (lonTheta s) ≤ 1 :=
  Real.cos_le_one _

/-- Complex strip coordinate
`(4*(2*j) + (1/2)*cos(θ s) + t*(4 - cos(θ s))) + ((1/2)*sin(θ s)) * I`
connecting `seamLeftComplex j (Circle.exp (θ s))` at `t = 0` to
`seamRightComplex j (Circle.exp (θ s))` at `t = 1`. -/
private def lonStrip (j : ℕ) (t s : I) : ℂ :=
  ((4 * ((2 * j : ℕ) : ℝ) + (1 / 2) * Real.cos (lonTheta s) +
      (t : ℝ) * (4 - Real.cos (lonTheta s)) : ℝ) : ℂ) +
    (((1 / 2) * Real.sin (lonTheta s) : ℝ) : ℂ) * Complex.I

private lemma lonStrip_re (j : ℕ) (t s : I) :
    (lonStrip j t s).re =
      4 * ((2 * j : ℕ) : ℝ) + (1 / 2) * Real.cos (lonTheta s) +
        (t : ℝ) * (4 - Real.cos (lonTheta s)) := by
  simp only [lonStrip, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
    sub_self, add_zero]

private lemma lonStrip_im (j : ℕ) (t s : I) :
    (lonStrip j t s).im = (1 / 2) * Real.sin (lonTheta s) := by
  simp only [lonStrip, add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
    add_zero, zero_add]

private lemma lonStrip_zero (j : ℕ) (s : I) :
    (lonStrip j 0 s : OnePoint ℂ) = seamLeftPt j (Circle.exp (lonTheta s)) := by
  congr 1
  rw [seamLeftComplex_def, Circle.coe_exp, Complex.exp_mul_I, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin]
  apply Complex.ext
  · rw [lonStrip_re]
    simp only [Set.Icc.coe_zero, zero_mul, add_zero, add_re, mul_re, re_ofNat, ofReal_re,
      im_ofNat, ofReal_im, mul_zero, sub_zero, one_div, inv_re, normSq_ofNat, div_self_mul_self',
      inv_im, neg_zero, zero_div, I_re, I_im, mul_one, sub_self]
  · rw [lonStrip_im]
    simp only [add_im, mul_im, re_ofNat, ofReal_im, mul_zero, im_ofNat, ofReal_re, zero_mul,
      add_zero, one_div, inv_re, normSq_ofNat, inv_im, neg_zero, zero_div, I_im, mul_one, I_re,
      zero_add]
    ring

private lemma lonStrip_one (j : ℕ) (s : I) :
    (lonStrip j 1 s : OnePoint ℂ) = seamRightPt j (Circle.exp (lonTheta s)) := by
  congr 1
  rw [seamRightComplex_def, Circle.coe_exp, Complex.exp_mul_I, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin]
  apply Complex.ext
  · rw [lonStrip_re]
    simp only [Set.Icc.coe_one, one_mul, sub_re, mul_re, re_ofNat, ofReal_re, im_ofNat, ofReal_im,
      mul_zero, sub_zero, one_div, inv_re, normSq_ofNat, inv_im, neg_zero, zero_div,
      star_add, star_mul, Complex.star_def, Complex.conj_ofReal, Complex.conj_I, add_re,
      neg_re, I_re, I_im, neg_mul]
    push_cast; ring
  · rw [lonStrip_im]
    simp only [sub_im, mul_im, re_ofNat, ofReal_im, mul_zero, im_ofNat, ofReal_re, zero_mul,
      add_zero, one_div, inv_re, normSq_ofNat, inv_im, neg_zero, zero_div,
      star_add, star_mul, Complex.star_def, Complex.conj_ofReal, Complex.conj_I, add_im,
      neg_im, I_im, I_re, neg_re, zero_add]
    ring

private lemma lonStrip_half (j : ℕ) (t : I) :
    lonStrip j t ⟨1 / 2, by norm_num, by norm_num⟩ = handleLongitudeSeg j t := by
  rw [handleLongitudeSeg_def]
  apply Complex.ext
  · rw [lonStrip_re]; simp [lonTheta]; ring
  · rw [lonStrip_im]; simp [lonTheta]

private lemma norm_lonStrip_sub_left_sq (j : ℕ) (t s : I) :
    ‖lonStrip j t s - (4 * ((2 * j : ℕ) : ℝ) : ℂ)‖ ^ 2 =
      ((1 / 2) * Real.cos (lonTheta s) + (t : ℝ) * (4 - Real.cos (lonTheta s))) ^ 2 +
        ((1 / 2) * Real.sin (lonTheta s)) ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  have hre : (lonStrip j t s - (4 * ((2 * j : ℕ) : ℝ) : ℂ)).re =
      (1 / 2) * Real.cos (lonTheta s) + (t : ℝ) * (4 - Real.cos (lonTheta s)) := by
    simp only [sub_re, lonStrip_re, mul_re, re_ofNat, ofReal_re, im_ofNat, ofReal_im, mul_zero,
      sub_zero]
    ring
  have him : (lonStrip j t s - (4 * ((2 * j : ℕ) : ℝ) : ℂ)).im =
      (1 / 2) * Real.sin (lonTheta s) := by
    simp only [sub_im, lonStrip_im, mul_im, re_ofNat, ofReal_im, mul_zero, im_ofNat, ofReal_re,
      zero_mul, add_zero, sub_zero]
  rw [hre, him]; ring

private lemma norm_lonStrip_sub_right_sq (j : ℕ) (t s : I) :
    ‖lonStrip j t s - (4 * ((2 * j + 1 : ℕ) : ℝ) : ℂ)‖ ^ 2 =
      ((1 / 2) * Real.cos (lonTheta s) + (1 - (t : ℝ)) * (4 - Real.cos (lonTheta s))) ^ 2 +
        ((1 / 2) * Real.sin (lonTheta s)) ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  have hre : (lonStrip j t s - (4 * ((2 * j + 1 : ℕ) : ℝ) : ℂ)).re =
      -((1 / 2) * Real.cos (lonTheta s) + (1 - (t : ℝ)) * (4 - Real.cos (lonTheta s))) := by
    simp only [sub_re, lonStrip_re, mul_re, re_ofNat, ofReal_re, im_ofNat, ofReal_im, mul_zero,
      sub_zero]
    push_cast; ring
  have him : (lonStrip j t s - (4 * ((2 * j + 1 : ℕ) : ℝ) : ℂ)).im =
      (1 / 2) * Real.sin (lonTheta s) := by
    simp only [sub_im, lonStrip_im, mul_im, re_ofNat, ofReal_im, mul_zero, im_ofNat, ofReal_re,
      zero_mul, add_zero, sub_zero]
  rw [hre, him]; ring

private lemma lonStrip_dist_other (j k : ℕ) (t s : I) (hk1 : k ≠ 2 * j) (hk2 : k ≠ 2 * j + 1) :
    (4 : ℝ) < ‖lonStrip j t s - (4 * (k : ℝ) : ℂ)‖ := by
  have hc := cos_lonTheta_pos s
  have hc1 := cos_lonTheta_le_one s
  have hre_le := Complex.abs_re_le_norm (lonStrip j t s - (4 * (k : ℝ) : ℂ))
  have hre : (lonStrip j t s - (4 * (k : ℝ) : ℂ)).re =
      4 * ((2 * j : ℕ) : ℝ) + (1 / 2) * Real.cos (lonTheta s) +
        (t : ℝ) * (4 - Real.cos (lonTheta s)) - 4 * (k : ℝ) := by
    simp only [sub_re, lonStrip_re, mul_re, re_ofNat, ofReal_re, im_ofNat, ofReal_im, mul_zero,
      sub_zero]
  rw [hre] at hre_le
  have ht0 := t.2.1; have ht1 := t.2.2
  have hterm0 : 0 ≤ (t : ℝ) * (4 - Real.cos (lonTheta s)) := mul_nonneg ht0 (by linarith)
  have hterm1 : (t : ℝ) * (4 - Real.cos (lonTheta s)) ≤ 4 - Real.cos (lonTheta s) := by nlinarith
  rcases lt_or_gt_of_ne hk1 with hlt | hgt
  · have hk_le : (k : ℝ) + 1 ≤ ((2 * j : ℕ) : ℝ) := by exact_mod_cast hlt
    rw [abs_of_pos (by linarith)] at hre_le; linarith
  · have hk_ge : ((2 * j : ℕ) : ℝ) + 2 ≤ (k : ℝ) := by
      have : 2 * j + 2 ≤ k := by omega
      exact_mod_cast this
    rw [abs_of_neg (by linarith)] at hre_le; linarith

private lemma lonStrip_mem_handleDomain (g : ℕ) (j : Fin g) (t s : I) :
    (lonStrip j.1 t s : OnePoint ℂ) ∈ handleDomain g := by
  rw [coe_mem_handleDomain_iff]; intro k
  have hc := cos_lonTheta_pos s
  have hc1 := cos_lonTheta_le_one s
  have hsc : Real.cos (lonTheta s) ^ 2 + Real.sin (lonTheta s) ^ 2 = 1 :=
    Real.cos_sq_add_sin_sq (lonTheta s)
  by_cases hk1 : k.1 = 2 * j.1
  · rw [hk1]
    have hnn : 0 ≤ (t : ℝ) * (4 - Real.cos (lonTheta s)) := mul_nonneg t.2.1 (by linarith)
    have hsq : (1 / 2 : ℝ) ^ 2 ≤ ‖lonStrip j.1 t s - (4 * ((2 * j.1 : ℕ) : ℝ) : ℂ)‖ ^ 2 := by
      rw [norm_lonStrip_sub_left_sq]
      nlinarith
    nlinarith [norm_nonneg (lonStrip j.1 t s - (4 * ((2 * j.1 : ℕ) : ℝ) : ℂ))]
  · by_cases hk2 : k.1 = 2 * j.1 + 1
    · rw [hk2]
      have hnn : 0 ≤ (1 - (t : ℝ)) * (4 - Real.cos (lonTheta s)) :=
        mul_nonneg (sub_nonneg.mpr t.2.2) (by linarith)
      have hsq : (1 / 2 : ℝ) ^ 2 ≤ ‖lonStrip j.1 t s - (4 * ((2 * j.1 + 1 : ℕ) : ℝ) : ℂ)‖ ^ 2 := by
        rw [norm_lonStrip_sub_right_sq]
        nlinarith
      nlinarith [norm_nonneg (lonStrip j.1 t s - (4 * ((2 * j.1 + 1 : ℕ) : ℝ) : ℂ))]
    · linarith [lonStrip_dist_other j.1 k.1 t s hk1 hk2]

private lemma lonStrip_mem_handleComplDisks {g : ℕ} {j : Fin g} {t s : I}
    (ht0 : 0 < (t : ℝ)) (ht1 : (t : ℝ) < 1) :
    (lonStrip j.1 t s : OnePoint ℂ) ∈ handleComplDisks g := by
  rw [coe_mem_handleComplDisks_iff]; intro k
  have hc := cos_lonTheta_pos s
  have hc1 := cos_lonTheta_le_one s
  have hsc : Real.cos (lonTheta s) ^ 2 + Real.sin (lonTheta s) ^ 2 = 1 :=
    Real.cos_sq_add_sin_sq (lonTheta s)
  by_cases hk1 : k.1 = 2 * j.1
  · rw [hk1]
    have hpos : 0 < (t : ℝ) * (4 - Real.cos (lonTheta s)) := mul_pos ht0 (by linarith)
    have hsq : (1 / 2 : ℝ) ^ 2 < ‖lonStrip j.1 t s - (4 * ((2 * j.1 : ℕ) : ℝ) : ℂ)‖ ^ 2 := by
      rw [norm_lonStrip_sub_left_sq]
      nlinarith
    nlinarith [norm_nonneg (lonStrip j.1 t s - (4 * ((2 * j.1 : ℕ) : ℝ) : ℂ))]
  · by_cases hk2 : k.1 = 2 * j.1 + 1
    · rw [hk2]
      have hpos : 0 < (1 - (t : ℝ)) * (4 - Real.cos (lonTheta s)) :=
        mul_pos (by linarith) (by linarith)
      have hsq : (1 / 2 : ℝ) ^ 2 < ‖lonStrip j.1 t s - (4 * ((2 * j.1 + 1 : ℕ) : ℝ) : ℂ)‖ ^ 2 := by
        rw [norm_lonStrip_sub_right_sq]
        nlinarith
      nlinarith [norm_nonneg (lonStrip j.1 t s - (4 * ((2 * j.1 + 1 : ℕ) : ℝ) : ℂ))]
    · linarith [lonStrip_dist_other j.1 k.1 t s hk1 hk2]

private lemma sin_lonTheta_injective {a b : I}
    (h : Real.sin (lonTheta a) = Real.sin (lonTheta b)) : a = b := by
  have heq := Real.strictMonoOn_sin.injOn (lonTheta_mem_Icc_pi_div_two a)
    (lonTheta_mem_Icc_pi_div_two b) h
  exact Subtype.ext (by unfold lonTheta at heq; linarith)

private lemma circleExp_lonTheta_injective {a b : I}
    (h : Circle.exp (lonTheta a) = Circle.exp (lonTheta b)) : a = b := by
  have him := congrArg (fun c : Circle ↦ (c : ℂ).im) h
  simp only [Circle.coe_exp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero, zero_add] at him
  exact sin_lonTheta_injective him

private lemma lonStrip_quot_eq_iff {g : ℕ} {j : Fin g} {t₁ t₂ s₁ s₂ : I} :
    handleQuot g ⟨(lonStrip j.1 t₁ s₁ : OnePoint ℂ), lonStrip_mem_handleDomain g j t₁ s₁⟩ =
      handleQuot g ⟨(lonStrip j.1 t₂ s₂ : OnePoint ℂ), lonStrip_mem_handleDomain g j t₂ s₂⟩ ↔
      s₁ = s₂ ∧ (t₁ = t₂ ∨ (t₁ = 0 ∧ t₂ = 1) ∨ (t₁ = 1 ∧ t₂ = 0)) := by
  constructor
  · intro heq
    have h1 : ∀ a b : I, (0 : ℝ) < (a : ℝ) → (a : ℝ) < 1 →
        handleQuot g ⟨(lonStrip j.1 a s₁ : OnePoint ℂ), lonStrip_mem_handleDomain g j a s₁⟩ =
        handleQuot g ⟨(lonStrip j.1 b s₂ : OnePoint ℂ), lonStrip_mem_handleDomain g j b s₂⟩ →
        s₁ = s₂ ∧ a = b := by
      intro a b ha0 ha1 hq
      have hrel := handleGluingRel_eq_of_mem_handleComplDisks
        (lonStrip_mem_handleComplDisks (g := g) (j := j) (s := s₁) ha0 ha1)
        (handleQuot_eq_iff.mp hq)
      have hc := OnePoint.coe_eq_coe.mp (congrArg Subtype.val hrel)
      have him := congrArg Complex.im hc
      simp only [lonStrip_im] at him
      have hs : s₁ = s₂ := sin_lonTheta_injective (by linarith)
      subst hs
      have hre := congrArg Complex.re hc
      simp only [lonStrip_re] at hre
      have hpos : (0 : ℝ) < 4 - Real.cos (lonTheta s₁) := by linarith [cos_lonTheta_le_one s₁]
      exact ⟨rfl, Subtype.ext (by nlinarith)⟩
    by_cases h10 : t₁ = 0
    · subst h10
      by_cases h20 : t₂ = 0
      · subst h20
        rcases handleQuot_eq_iff.mp heq with hsub | ⟨m, u, ⟨hL, hR⟩ | ⟨hR, hL⟩⟩
        · have hc := OnePoint.coe_eq_coe.mp (congrArg Subtype.val hsub)
          have him := congrArg Complex.im hc
          simp only [lonStrip_im] at him
          exact ⟨sin_lonTheta_injective (by linarith), Or.inl rfl⟩
        · dsimp only at hR
          exact absurd ((lonStrip_zero j.1 s₂).symm.trans hR)
            (seamLeftPt_ne_seamRightPt j.1 m.1 _ u)
        · dsimp only at hR
          exact absurd ((lonStrip_zero j.1 s₁).symm.trans hR)
            (seamLeftPt_ne_seamRightPt j.1 m.1 _ u)
      · by_cases h21 : t₂ = 1
        · subst h21
          rcases handleQuot_eq_iff.mp heq with hsub | ⟨m, u, ⟨hL, hR⟩ | ⟨hR, hL⟩⟩
          · have hv : (lonStrip j.1 0 s₁ : OnePoint ℂ) = (lonStrip j.1 1 s₂ : OnePoint ℂ) :=
              congrArg Subtype.val hsub
            exact absurd ((lonStrip_zero j.1 s₁).symm.trans (hv.trans (lonStrip_one j.1 s₂)))
              (seamLeftPt_ne_seamRightPt j.1 j.1 _ _)
          · dsimp only at hL hR
            have hp1 : (j.1, Circle.exp (lonTheta s₁)) = (m.1, u) :=
              seamLeftPt_injective ((lonStrip_zero j.1 s₁).symm.trans hL)
            have hp2 : (j.1, Circle.exp (lonTheta s₂)) = (m.1, u) :=
              seamRightPt_injective ((lonStrip_one j.1 s₂).symm.trans hR)
            exact ⟨circleExp_lonTheta_injective ((congrArg Prod.snd hp1).trans
              (congrArg Prod.snd hp2).symm), Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
          · dsimp only at hR
            exact absurd ((lonStrip_zero j.1 s₁).symm.trans hR)
              (seamLeftPt_ne_seamRightPt j.1 m.1 _ u)
        · exfalso
          have h20' : 0 < (t₂ : ℝ) := lt_of_le_of_ne t₂.2.1 (fun h ↦ h20 (Subtype.ext h.symm))
          have h21' : (t₂ : ℝ) < 1 := lt_of_le_of_ne t₂.2.2 (fun h ↦ h21 (Subtype.ext h))
          have hrel := handleGluingRel_eq_of_mem_handleComplDisks
            (lonStrip_mem_handleComplDisks (g := g) (j := j) (s := s₂) h20' h21')
            (handleQuot_eq_iff.mp heq.symm)
          have hmem : (lonStrip j.1 0 s₁ : OnePoint ℂ) ∈ handleComplDisks g := by
            have hv : (lonStrip j.1 t₂ s₂ : OnePoint ℂ) = (lonStrip j.1 0 s₁ : OnePoint ℂ) :=
              congrArg Subtype.val hrel
            rw [← hv]
            exact lonStrip_mem_handleComplDisks h20' h21'
          rw [lonStrip_zero, seamLeftPt_def, coe_mem_handleComplDisks_iff] at hmem
          have hlt := hmem ⟨2 * j.1, by omega⟩
          change (1 / 2 : ℝ) < ‖seamLeftComplex j.1 _ - (4 * ((2 * j.1 : ℕ) : ℝ) : ℂ)‖ at hlt
          rw [norm_seamLeft_sub] at hlt; linarith
    · by_cases h11 : t₁ = 1
      · subst h11
        by_cases h20 : t₂ = 0
        · subst h20
          rcases handleQuot_eq_iff.mp heq with hsub | ⟨m, u, ⟨hL, hR⟩ | ⟨hR, hL⟩⟩
          · have hv : (lonStrip j.1 1 s₁ : OnePoint ℂ) = (lonStrip j.1 0 s₂ : OnePoint ℂ) :=
              congrArg Subtype.val hsub
            exact absurd ((lonStrip_zero j.1 s₂).symm.trans (hv.symm.trans (lonStrip_one j.1 s₁)))
              (seamLeftPt_ne_seamRightPt j.1 j.1 _ _)
          · dsimp only at hL
            exact absurd (hL.symm.trans (lonStrip_one j.1 s₁))
              (seamLeftPt_ne_seamRightPt m.1 j.1 u _)
          · dsimp only at hL hR
            have hp1 : (j.1, Circle.exp (lonTheta s₁)) = (m.1, u) :=
              seamRightPt_injective ((lonStrip_one j.1 s₁).symm.trans hR)
            have hp2 : (j.1, Circle.exp (lonTheta s₂)) = (m.1, u) :=
              seamLeftPt_injective ((lonStrip_zero j.1 s₂).symm.trans hL)
            exact ⟨circleExp_lonTheta_injective ((congrArg Prod.snd hp1).trans
              (congrArg Prod.snd hp2).symm), Or.inr (Or.inr ⟨rfl, rfl⟩)⟩
        · by_cases h21 : t₂ = 1
          · subst h21
            rcases handleQuot_eq_iff.mp heq with hsub | ⟨m, u, ⟨hL, hR⟩ | ⟨hR, hL⟩⟩
            · have hc := OnePoint.coe_eq_coe.mp (congrArg Subtype.val hsub)
              have him := congrArg Complex.im hc
              simp only [lonStrip_im] at him
              exact ⟨sin_lonTheta_injective (by linarith), Or.inl rfl⟩
            · dsimp only at hL
              exact absurd (hL.symm.trans (lonStrip_one j.1 s₁))
                (seamLeftPt_ne_seamRightPt m.1 j.1 u _)
            · dsimp only at hL
              exact absurd (hL.symm.trans (lonStrip_one j.1 s₂))
                (seamLeftPt_ne_seamRightPt m.1 j.1 u _)
          · exfalso
            have h20' : 0 < (t₂ : ℝ) := lt_of_le_of_ne t₂.2.1 (fun h ↦ h20 (Subtype.ext h.symm))
            have h21' : (t₂ : ℝ) < 1 := lt_of_le_of_ne t₂.2.2 (fun h ↦ h21 (Subtype.ext h))
            have hrel := handleGluingRel_eq_of_mem_handleComplDisks
              (lonStrip_mem_handleComplDisks (g := g) (j := j) (s := s₂) h20' h21')
              (handleQuot_eq_iff.mp heq.symm)
            have hmem : (lonStrip j.1 1 s₁ : OnePoint ℂ) ∈ handleComplDisks g := by
              have hv : (lonStrip j.1 t₂ s₂ : OnePoint ℂ) = (lonStrip j.1 1 s₁ : OnePoint ℂ) :=
                congrArg Subtype.val hrel
              rw [← hv]
              exact lonStrip_mem_handleComplDisks h20' h21'
            rw [lonStrip_one, seamRightPt_def, coe_mem_handleComplDisks_iff] at hmem
            have hlt := hmem ⟨2 * j.1 + 1, by omega⟩
            change (1 / 2 : ℝ) <
              ‖seamRightComplex j.1 _ - (4 * ((2 * j.1 + 1 : ℕ) : ℝ) : ℂ)‖ at hlt
            rw [norm_seamRight_sub] at hlt; linarith
      · have h10' : 0 < (t₁ : ℝ) := lt_of_le_of_ne t₁.2.1 (fun h ↦ h10 (Subtype.ext h.symm))
        have h11' : (t₁ : ℝ) < 1 := lt_of_le_of_ne t₁.2.2 (fun h ↦ h11 (Subtype.ext h))
        obtain ⟨hs, ht⟩ := h1 t₁ t₂ h10' h11' heq
        exact ⟨hs, Or.inl ht⟩
  · rintro ⟨rfl, rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · rfl
    · have h0 : (⟨(lonStrip j.1 0 s₁ : OnePoint ℂ), lonStrip_mem_handleDomain g j 0 s₁⟩ :
          handleDomain g) = ⟨seamLeftPt j.1 (Circle.exp (lonTheta s₁)),
            seamLeftPt_mem_handleDomain g j (Circle.exp (lonTheta s₁))⟩ :=
        Subtype.ext (lonStrip_zero j.1 s₁)
      have h1 : (⟨seamRightPt j.1 (Circle.exp (lonTheta s₁)),
          seamRightPt_mem_handleDomain g j (Circle.exp (lonTheta s₁))⟩ : handleDomain g) =
          ⟨(lonStrip j.1 1 s₁ : OnePoint ℂ), lonStrip_mem_handleDomain g j 1 s₁⟩ :=
        Subtype.ext (lonStrip_one j.1 s₁).symm
      exact (congrArg (handleQuot g) h0).trans
        ((handleQuot_seam_glue g j (Circle.exp (lonTheta s₁))).trans (congrArg (handleQuot g) h1))
    · have h1 : (⟨(lonStrip j.1 1 s₁ : OnePoint ℂ), lonStrip_mem_handleDomain g j 1 s₁⟩ :
          handleDomain g) = ⟨seamRightPt j.1 (Circle.exp (lonTheta s₁)),
            seamRightPt_mem_handleDomain g j (Circle.exp (lonTheta s₁))⟩ :=
        Subtype.ext (lonStrip_one j.1 s₁)
      have h0 : (⟨seamLeftPt j.1 (Circle.exp (lonTheta s₁)),
          seamLeftPt_mem_handleDomain g j (Circle.exp (lonTheta s₁))⟩ : handleDomain g) =
          ⟨(lonStrip j.1 0 s₁ : OnePoint ℂ), lonStrip_mem_handleDomain g j 0 s₁⟩ :=
        Subtype.ext (lonStrip_zero j.1 s₁).symm
      exact (congrArg (handleQuot g) h1).trans
        ((handleQuot_seam_glue g j (Circle.exp (lonTheta s₁))).symm.trans
          (congrArg (handleQuot g) h0))

private def qI : I → AddCircle (1 : ℝ) := fun t ↦ (t : ℝ)

private lemma qI_surjective : Function.Surjective qI := by
  intro x
  obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective x
  refine ⟨⟨Int.fract r, Int.fract_nonneg r, (Int.fract_lt_one r).le⟩, ?_⟩
  change ((Int.fract r : ℝ) : AddCircle (1 : ℝ)) = (r : AddCircle (1 : ℝ))
  rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
  refine ⟨⌊r⌋, ?_⟩
  simp only [Int.fract, zsmul_eq_mul, mul_one]; ring

private lemma qI_eq_iff (t₁ t₂ : I) :
    qI t₁ = qI t₂ ↔ t₁ = t₂ ∨ (t₁ = 0 ∧ t₂ = 1) ∨ (t₁ = 1 ∧ t₂ = 0) := by
  simp only [qI, QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff, zsmul_eq_mul, mul_one]
  constructor
  · rintro ⟨m, hm⟩
    have hm_le : m ≤ 1 := by exact_mod_cast (by linarith [t₁.2.1, t₁.2.2, t₂.2.1, t₂.2.2, hm] :
      (m : ℝ) ≤ 1)
    have hm_ge : -1 ≤ m := by exact_mod_cast (by linarith [t₁.2.1, t₁.2.2, t₂.2.1, t₂.2.2, hm] :
      (-1 : ℝ) ≤ m)
    have hm_int : m = -1 ∨ m = 0 ∨ m = 1 := by omega
    rcases hm_int with rfl | rfl | rfl <;> push_cast at hm
    · right; right
      exact ⟨Subtype.ext (by simp only [Set.Icc.coe_one]; linarith [t₁.2.2, t₂.2.1]),
        Subtype.ext (by simp only [Set.Icc.coe_zero]; linarith [t₁.2.2, t₂.2.1])⟩
    · left; exact Subtype.ext (by linarith)
    · right; left
      exact ⟨Subtype.ext (by simp only [Set.Icc.coe_zero]; linarith [t₁.2.1, t₂.2.2]),
        Subtype.ext (by simp only [Set.Icc.coe_one]; linarith [t₁.2.1, t₂.2.2])⟩
  · rintro (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩
    · exact ⟨-1, by simp⟩

private lemma isQuotientMap_qI_prod :
    Topology.IsQuotientMap (Prod.map qI (id : I → I)) := by
  have hcont : Continuous (Prod.map qI (id : I → I)) :=
    ((QuotientAddGroup.continuous_mk).comp continuous_subtype_val).prodMap continuous_id
  have hsurj : Function.Surjective (Prod.map qI (id : I → I)) :=
    qI_surjective.prodMap Function.surjective_id
  exact hcont.isClosedMap.isQuotientMap hcont hsurj

/-- Explicit admissible annular collar `CompactAnnulus → HandleSurface g` centered on
`handleLongitudeCurve g j`, obtained by descending the horizontal strip `lonStrip j t s` across
the boundary gluing `seamLeftPt j (exp (θ s)) ~ seamRightPt j (exp (θ s))`. -/
def handleLongitudeCollar (g : ℕ) (j : Fin g) : C(CompactAnnulus, HandleSurface g) where
  toFun p :=
    handleQuot g ⟨(lonStrip j.1 (qI_surjective p.1).choose p.2 : OnePoint ℂ),
      lonStrip_mem_handleDomain g j _ p.2⟩
  continuous_toFun := by
    refine isQuotientMap_qI_prod.continuous_iff.mpr ?_
    have hcomp : (fun p : CompactAnnulus ↦
        handleQuot g ⟨(lonStrip j.1 (qI_surjective p.1).choose p.2 : OnePoint ℂ),
          lonStrip_mem_handleDomain g j _ p.2⟩) ∘ Prod.map qI id =
        fun p : I × I ↦ handleQuot g ⟨(lonStrip j.1 p.1 p.2 : OnePoint ℂ),
          lonStrip_mem_handleDomain g j p.1 p.2⟩ := by
      ext ⟨t, s⟩
      exact lonStrip_quot_eq_iff.mpr ⟨rfl, (qI_eq_iff _ _).mp (qI_surjective (qI t)).choose_spec⟩
    rw [hcomp]
    refine (continuous_handleQuot g).comp (Continuous.subtype_mk ?_ _)
    refine OnePoint.continuous_coe.comp ?_
    have hθ : Continuous (fun p : I × I ↦ lonTheta p.2) := by
      unfold lonTheta; fun_prop
    exact (Complex.continuous_ofReal.comp
      ((continuous_const.add (continuous_const.mul (Real.continuous_cos.comp hθ))).add
        ((continuous_subtype_val.comp continuous_fst).mul
          (continuous_const.sub (Real.continuous_cos.comp hθ))))).add
      ((Complex.continuous_ofReal.comp
        (continuous_const.mul (Real.continuous_sin.comp hθ))).mul continuous_const)

private lemma handleLongitudeCollar_apply_qI (g : ℕ) (j : Fin g) (t s : I) :
    handleLongitudeCollar g j (qI t, s) =
      handleQuot g ⟨(lonStrip j.1 t s : OnePoint ℂ), lonStrip_mem_handleDomain g j t s⟩ :=
  lonStrip_quot_eq_iff.mpr ⟨rfl, (qI_eq_iff _ _).mp (qI_surjective (qI t)).choose_spec⟩

/-- `handleLongitudeCollar g j` is an admissible annular collar on `HandleSurface g`. -/
theorem isAnnularCollar_handleLongitudeCollar (g : ℕ) (j : Fin g) :
    IsAnnularCollar (∅ : Set (HandleSurface g)) (handleLongitudeCollar g j) := by
  refine IsAnnularCollar.of_injective ?_ ?_ (Set.disjoint_empty _)
  · rintro ⟨x₁, s₁⟩ ⟨x₂, s₂⟩ h
    obtain ⟨t₁, rfl⟩ := qI_surjective x₁
    obtain ⟨t₂, rfl⟩ := qI_surjective x₂
    rw [handleLongitudeCollar_apply_qI, handleLongitudeCollar_apply_qI, lonStrip_quot_eq_iff] at h
    exact Prod.ext ((qI_eq_iff t₁ t₂).mpr h.2) h.1
  · let U : Set (OnePoint ℂ) :=
      OnePoint.some '' {z : ℂ |
        4 * ((2 * j.1 : ℕ) : ℝ) < z.re ∧
        z.re < 4 * ((2 * j.1 : ℕ) : ℝ) + 4 ∧
        |z.im| < (1 / 2) * Real.sin (1 / 4)}
    have hU_open : IsOpen U :=
      OnePoint.isOpen_image_coe.mpr <|
        (isOpen_lt continuous_const Complex.continuous_re).inter <|
          (isOpen_lt Complex.continuous_re continuous_const).inter <|
            isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const
    have hpi : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
    have hsin_lt : ∀ s : I, 0 < (s : ℝ) → (s : ℝ) < 1 →
        |Real.sin (lonTheta s)| < Real.sin (1 / 4) := by
      intro s hs0 hs1
      have habs : |lonTheta s| < 1 / 4 := by
        rw [lonTheta, abs_lt]; constructor <;> linarith
      rw [abs_lt] at habs ⊢
      have hm1 : -(Real.pi / 2) ≤ -(1 / 4 : ℝ) := by linarith
      have hm2 : (1 / 4 : ℝ) ≤ Real.pi / 2 := by linarith
      have hsin_neg : Real.sin (-(1 / 4)) = -Real.sin (1 / 4) := Real.sin_neg (1 / 4)
      constructor
      · rw [← hsin_neg]
        exact Real.strictMonoOn_sin ⟨hm1, by linarith⟩ (lonTheta_mem_Icc_pi_div_two s) habs.1
      · exact Real.strictMonoOn_sin (lonTheta_mem_Icc_pi_div_two s) ⟨by linarith, hm2⟩ habs.2
    have hpre : handleQuot g ⁻¹' (handleLongitudeCollar g j '' annulusInterior) =
        Subtype.val ⁻¹' U := by
      ext ⟨x, hx⟩
      simp only [mem_preimage, mem_image, mem_annulusInterior_iff]
      constructor
      · rintro ⟨⟨θ, s⟩, ⟨hs0, hs1⟩, hq⟩
        obtain ⟨t, rfl⟩ := qI_surjective θ
        rw [handleLongitudeCollar_apply_qI] at hq
        have hstrip_U (t' : I) : (lonStrip j.1 t' s : OnePoint ℂ) ∈ U := by
          refine ⟨lonStrip j.1 t' s, ?_, rfl⟩
          have hc := cos_lonTheta_pos s
          have hc1 := cos_lonTheta_le_one s
          have hsin := hsin_lt s hs0 hs1
          refine ⟨?_, ?_, ?_⟩
          · rw [lonStrip_re]; nlinarith [t'.2.1]
          · rw [lonStrip_re]; nlinarith [t'.2.2]
          · rw [lonStrip_im, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; linarith
        rcases handleQuot_eq_iff.mp hq with hsub | ⟨m, u, ⟨hL, hR⟩ | ⟨hR, hL⟩⟩
        · have hx_eq : x = (lonStrip j.1 t s : OnePoint ℂ) := (congrArg Subtype.val hsub).symm
          rw [hx_eq]; exact hstrip_U t
        · dsimp only at hL hR
          have ht0 : t = 0 := by
            by_contra ht0
            by_cases ht1 : t = 1
            · subst ht1
              exact seamLeftPt_ne_seamRightPt m.1 j.1 u _ (hL.symm.trans (lonStrip_one j.1 s))
            · have hxc := lonStrip_mem_handleComplDisks (g := g) (j := j) (s := s)
                (lt_of_le_of_ne t.2.1 (fun h ↦ ht0 (Subtype.ext h.symm)))
                (lt_of_le_of_ne t.2.2 (fun h ↦ ht1 (Subtype.ext h)))
              rw [hL, seamLeftPt_def, coe_mem_handleComplDisks_iff] at hxc
              have hlt := hxc ⟨2 * m.1, by omega⟩
              change (1 / 2 : ℝ) < ‖seamLeftComplex m.1 u - (4 * ((2 * m.1 : ℕ) : ℝ) : ℂ)‖ at hlt
              rw [norm_seamLeft_sub] at hlt; linarith
          subst ht0
          have hp : (j.1, Circle.exp (lonTheta s)) = (m.1, u) :=
            seamLeftPt_injective ((lonStrip_zero j.1 s).symm.trans hL)
          have hmj : m.1 = j.1 := (congrArg Prod.fst hp).symm
          have hu : u = Circle.exp (lonTheta s) := (congrArg Prod.snd hp).symm
          have hx_eq : x = (lonStrip j.1 1 s : OnePoint ℂ) := by
            rw [hR, hmj, hu, ← lonStrip_one]
          rw [hx_eq]; exact hstrip_U 1
        · dsimp only at hL hR
          have ht1 : t = 1 := by
            by_contra ht1
            by_cases ht0 : t = 0
            · subst ht0
              exact seamLeftPt_ne_seamRightPt j.1 m.1 _ u ((lonStrip_zero j.1 s).symm.trans hR)
            · have hxc := lonStrip_mem_handleComplDisks (g := g) (j := j) (s := s)
                (lt_of_le_of_ne t.2.1 (fun h ↦ ht0 (Subtype.ext h.symm)))
                (lt_of_le_of_ne t.2.2 (fun h ↦ ht1 (Subtype.ext h)))
              rw [hR, seamRightPt_def, coe_mem_handleComplDisks_iff] at hxc
              have hlt := hxc ⟨2 * m.1 + 1, by omega⟩
              change (1 / 2 : ℝ) <
                ‖seamRightComplex m.1 u - (4 * ((2 * m.1 + 1 : ℕ) : ℝ) : ℂ)‖ at hlt
              rw [norm_seamRight_sub] at hlt; linarith
          subst ht1
          have hp : (j.1, Circle.exp (lonTheta s)) = (m.1, u) :=
            seamRightPt_injective ((lonStrip_one j.1 s).symm.trans hR)
          have hmj : m.1 = j.1 := (congrArg Prod.fst hp).symm
          have hu : u = Circle.exp (lonTheta s) := (congrArg Prod.snd hp).symm
          have hx_eq : x = (lonStrip j.1 0 s : OnePoint ℂ) := by
            rw [hL, hmj, hu, ← lonStrip_zero]
          rw [hx_eq]; exact hstrip_U 0
      · rintro ⟨z, ⟨hz1, hz2, hzim⟩, rfl⟩
        have hdom := (coe_mem_handleDomain_iff g z).mp hx
        have hsin_pos : Real.sin (1 / 4) ≤ 1 := Real.sin_le_one _
        have h2im_abs : |2 * z.im| < Real.sin (1 / 4) := by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
        set α : ℝ := Real.arcsin (2 * z.im)
        have hsin_α : Real.sin α = 2 * z.im :=
          Real.sin_arcsin (by linarith [(abs_lt.mp h2im_abs).1])
            (by linarith [(abs_lt.mp h2im_abs).2])
        have hα_lt : |α| < 1 / 4 := by
          have hα_mem : α ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
            ⟨Real.neg_pi_div_two_le_arcsin _, Real.arcsin_le_pi_div_two _⟩
          have h14_mem : (1 / 4 : ℝ) ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
            ⟨by linarith, by linarith⟩
          have hm14_mem : -(1 / 4 : ℝ) ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
            ⟨by linarith, by linarith⟩
          rw [abs_lt]; constructor
          · by_contra hle; push Not at hle
            have hmono := Real.strictMonoOn_sin.monotoneOn hα_mem hm14_mem hle
            rw [hsin_α, Real.sin_neg] at hmono
            linarith [(abs_lt.mp h2im_abs).1]
          · by_contra hle; push Not at hle
            have hmono := Real.strictMonoOn_sin.monotoneOn h14_mem hα_mem hle
            rw [hsin_α] at hmono
            linarith [(abs_lt.mp h2im_abs).2]
        let s : I := ⟨1 / 2 + 2 * α, by linarith [(abs_lt.mp hα_lt).1],
          by linarith [(abs_lt.mp hα_lt).2]⟩
        have hθs : lonTheta s = α := by unfold lonTheta s; ring
        have hcos_pos : 0 < Real.cos α := by rw [← hθs]; exact cos_lonTheta_pos s
        have hcos_le : Real.cos α ≤ 1 := Real.cos_le_one α
        have hsc : Real.cos α ^ 2 + (2 * z.im) ^ 2 = 1 := by
          rw [← hsin_α]; exact Real.cos_sq_add_sin_sq α
        have hre_lo : 4 * ((2 * j.1 : ℕ) : ℝ) + (1 / 2) * Real.cos α ≤ z.re := by
          have hd := hdom ⟨2 * j.1, by omega⟩
          have hsq : (1 / 2 : ℝ) ^ 2 ≤ ‖z - (4 * ((2 * j.1 : ℕ) : ℝ) : ℂ)‖ ^ 2 := by nlinarith
          rw [Complex.sq_norm, Complex.normSq_apply] at hsq
          simp only [sub_re, sub_im, mul_re, re_ofNat, ofReal_re, im_ofNat, ofReal_im, mul_zero,
            sub_zero, mul_im, zero_mul, zero_add] at hsq
          nlinarith
        have hre_hi : z.re ≤ 4 * ((2 * j.1 : ℕ) : ℝ) + 4 - (1 / 2) * Real.cos α := by
          have hd := hdom ⟨2 * j.1 + 1, by omega⟩
          have hsq : (1 / 2 : ℝ) ^ 2 ≤ ‖z - (4 * ((2 * j.1 + 1 : ℕ) : ℝ) : ℂ)‖ ^ 2 := by nlinarith
          rw [Complex.sq_norm, Complex.normSq_apply] at hsq
          simp only [sub_re, sub_im, mul_re, re_ofNat, ofReal_re, im_ofNat, ofReal_im, mul_zero,
            sub_zero, mul_im, zero_mul, zero_add] at hsq
          push_cast at hsq hz2 ⊢
          nlinarith
        have hden_pos : 0 < 4 - Real.cos α := by linarith
        let t : I := ⟨(z.re - (4 * ((2 * j.1 : ℕ) : ℝ) + (1 / 2) * Real.cos α)) / (4 - Real.cos α),
          div_nonneg (by linarith) hden_pos.le, (div_le_one hden_pos).mpr (by linarith)⟩
        refine ⟨(qI t, s), ⟨by change 0 < 1 / 2 + 2 * α; linarith [(abs_lt.mp hα_lt).1],
          by change 1 / 2 + 2 * α < 1; linarith [(abs_lt.mp hα_lt).2]⟩, ?_⟩
        rw [handleLongitudeCollar_apply_qI]
        apply congrArg (handleQuot g); apply Subtype.ext; apply congrArg OnePoint.some
        apply Complex.ext
        · rw [lonStrip_re, hθs]
          dsimp only [t]
          rw [div_mul_cancel₀ _ hden_pos.ne']; ring
        · rw [lonStrip_im, hθs, hsin_α]; ring
    rw [(isQuotientMap_handleQuot g).isOpen_preimage.symm, hpre]
    exact hU_open.preimage continuous_subtype_val

/-- The core circle `s = 1 / 2` of `handleLongitudeCollar g j` equals `handleLongitudeCurve g j`. -/
theorem handleLongitudeCollar_core (g : ℕ) (j : Fin g) :
    handleLongitudeCollar g j '' (Set.univ ×ˢ {⟨(1 / 2 : ℝ), by norm_num, by norm_num⟩}) =
      handleLongitudeCurve g j := by
  ext q
  simp only [mem_image, mem_prod, mem_univ, mem_singleton_iff, true_and,
    mem_handleLongitudeCurve_iff]
  constructor
  · rintro ⟨⟨x, s⟩, hs, rfl⟩
    subst hs
    obtain ⟨t, rfl⟩ := qI_surjective x
    refine ⟨t, ?_⟩
    rw [handleLongitudeCollar_apply_qI]
    exact congrArg (handleQuot g) (Subtype.ext (congrArg OnePoint.some (lonStrip_half j.1 t)))
  · rintro ⟨t, rfl⟩
    refine ⟨(qI t, ⟨1 / 2, by norm_num, by norm_num⟩), rfl, ?_⟩
    rw [handleLongitudeCollar_apply_qI]
    exact congrArg (handleQuot g) (Subtype.ext (congrArg OnePoint.some (lonStrip_half j.1 t)))

/-- For `i ≠ j`, the range of `handleLongitudeCollar g j` is disjoint from `handleSeamCurve g i`. -/
theorem disjoint_range_handleLongitudeCollar_handleSeamCurve (g : ℕ) {i j : Fin g} (hij : i ≠ j) :
    Disjoint (Set.range (handleLongitudeCollar g j)) (handleSeamCurve g i) := by
  rw [Set.disjoint_left]
  rintro q ⟨⟨x, s⟩, rfl⟩ hqi
  obtain ⟨t, rfl⟩ := qI_surjective x
  obtain ⟨u, hu⟩ := mem_handleSeamCurve_iff.mp hqi
  rw [handleLongitudeCollar_apply_qI] at hu
  have h2i_ne1 : 2 * i.1 ≠ 2 * j.1 := fun h ↦ hij (Fin.ext (by omega))
  have h2i_ne2 : 2 * i.1 ≠ 2 * j.1 + 1 := by omega
  have hdist := lonStrip_dist_other j.1 (2 * i.1) t s h2i_ne1 h2i_ne2
  rcases handleQuot_eq_iff.mp hu with hsub | ⟨m, v, ⟨hL, hR⟩ | ⟨hR, hL⟩⟩
  · have hc := OnePoint.coe_eq_coe.mp (congrArg Subtype.val hsub)
    rw [hc, norm_seamLeft_sub] at hdist; linarith
  · dsimp only at hR
    exact seamLeftPt_ne_seamRightPt i.1 m.1 u v hR
  · dsimp only at hL hR
    have hpair : (m.1, v) = (i.1, u) := seamLeftPt_injective hL.symm
    have hmi : m.1 = i.1 := congrArg Prod.fst hpair
    have hc : lonStrip j.1 t s = seamRightComplex i.1 v := by
      have := OnePoint.coe_eq_coe.mp hR
      rwa [hmi] at this
    have hdistR := lonStrip_dist_other j.1 (2 * i.1 + 1) t s (by omega)
      (fun h ↦ hij (Fin.ext (by omega)))
    rw [hc, norm_seamRight_sub] at hdistR; linarith

end LongitudeCollar

section LickorishTwists

/-- Finite Lickorish Dehn-twist generator set on `HandleSurface g`: the union of
`handleSeamAndBraidTwists g` (the `g` seam twists and $\binom{2g}{2}$ descended braid twists) with
the `g` canonical longitude twists along `handleLongitudeCollar g j`. -/
def handleLickorishTwists (g : ℕ) : Finset (Homeomorph.MappingClassGroup (HandleSurface g)) := by
  classical
  exact handleSeamAndBraidTwists g ∪
    Finset.univ.image (fun j : Fin g ↦
      Homeomorph.MappingClassGroup.mk
        ((isAnnularCollar_handleLongitudeCollar g j).twistHomeomorph 1))

/-- Every element of `handleLickorishTwists g` belongs to `dehnTwistGeneratorSet (HandleSurface g)`.
-/
theorem handleLickorishTwists_subset_dehnTwistGeneratorSet (g : ℕ) :
    (handleLickorishTwists g : Set (Homeomorph.MappingClassGroup (HandleSurface g))) ⊆
      Homeomorph.MappingClassGroup.dehnTwistGeneratorSet (HandleSurface g) := by
  classical
  intro x hx
  rw [handleLickorishTwists, Finset.mem_coe, Finset.mem_union] at hx
  rcases hx with hx | hx
  · exact handleSeamAndBraidTwists_subset_dehnTwistGeneratorSet g hx
  · obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hx
    exact Homeomorph.MappingClassGroup.mem_dehnTwistGeneratorSet_iff.mpr
      ⟨handleLongitudeCollar g j, isAnnularCollar_handleLongitudeCollar g j, rfl⟩

/-- `handleSeamAndBraidTwists g` is a subset of `handleLickorishTwists g`. -/
theorem handleSeamAndBraidTwists_subset_handleLickorishTwists (g : ℕ) :
    (handleSeamAndBraidTwists g : Set (Homeomorph.MappingClassGroup (HandleSurface g))) ⊆
      (handleLickorishTwists g : Set (Homeomorph.MappingClassGroup (HandleSurface g))) := by
  classical
  intro x hx
  rw [handleLickorishTwists, Finset.mem_coe, Finset.mem_union]
  exact Or.inl (Finset.mem_coe.mp hx)

/-- Each canonical longitude Dehn twist belongs to `handleLickorishTwists g`. -/
theorem mk_longitudeTwist_mem_handleLickorishTwists (g : ℕ) (j : Fin g) :
    Homeomorph.MappingClassGroup.mk
        ((isAnnularCollar_handleLongitudeCollar g j).twistHomeomorph 1) ∈
      (handleLickorishTwists g : Set (Homeomorph.MappingClassGroup (HandleSurface g))) := by
  classical
  rw [handleLickorishTwists, Finset.mem_coe, Finset.mem_union]
  exact Or.inr (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩)

end LickorishTwists

end TopologicalSpace
