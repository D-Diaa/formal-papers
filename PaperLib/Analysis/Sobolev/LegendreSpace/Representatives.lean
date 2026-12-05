module

public import PaperLib.Analysis.Sobolev.LegendreSpace.Basic
public import PaperLib.Analysis.Sobolev.LegendreSpace.IteratedLocallyAC
public import Mathlib.Algebra.Polynomial.Basic

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Sobolev.W1p.Interval.Representative
import TauCeti.Analysis.Sobolev.W1p.Interval.AbsolutelyContinuous
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Canonical Smooth and Polynomial Representatives in `LegendreH k`

Constructs the canonical $\mathrm{AC}_{\mathrm{loc}}^{k-1}((-1, 1))$ representative
`LegendreSobolev.acRep u` of `u : LegendreH (k + 1)` by gluing local `W1p.intervalRepresentativeL`
representatives on compact subintervals `[a, b] ⊂ (-1, 1)`, together with the constructors
`LegendreSobolev.ofIteratedLocallyAC`, `LegendreSobolev.ofContDiffOn`, and
`LegendreSobolev.ofPoly`.

## Main declarations

* `LegendreSobolev.acRep`, `LegendreSobolev.iteratedLocallyAC_acRep`,
  `LegendreSobolev.iteratedDeriv_acRep_ae`, `LegendreSobolev.continuousOn_iteratedDeriv_acRep`,
  `LegendreSobolev.contDiffOn_acRep`, `LegendreSobolev.acRep_eq_zero_of_notMem`,
  `LegendreSobolev.acRep_zero`, `LegendreSobolev.acRep_add`, `LegendreSobolev.acRep_neg`,
  `LegendreSobolev.acRep_sub`, `LegendreSobolev.acRep_smul`.
* `LegendreSobolev.ofIteratedLocallyAC`, `LegendreSobolev.deriv_ofIteratedLocallyAC_ae`,
  `LegendreSobolev.value_ofIteratedLocallyAC_ae`.
* `LegendreSobolev.ofContDiffOn`, `LegendreSobolev.deriv_ofContDiffOn_ae`,
  `LegendreSobolev.value_ofContDiffOn_ae`, `LegendreSobolev.acRep_ofContDiffOn_eqOn`.
* `LegendreSobolev.ofPoly`, `LegendreSobolev.deriv_ofPoly_ae`, `LegendreSobolev.value_ofPoly_ae`,
  `LegendreSobolev.acRep_ofPoly_eqOn`.
-/

public section

noncomputable section

namespace LegendreSobolev

open Filter MeasureTheory Polynomial Set TauCeti TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace Topology

section Representatives

private lemma memLp_restrict_Ioo_of_mem_legendreMeasure {m : ℕ} {a b : ℝ}
    (hab : a < b) (hsub : Icc a b ⊆ Ioo (-1 : ℝ) 1) (f : Lp ℝ 2 (legendreMeasure m)) :
    MemLp (f : ℝ → ℝ) 2 (volume.restrict (Ioo a b)) := by
  have hIoo : Ioo a b ⊆ Ioo (-1 : ℝ) 1 := Ioo_subset_Icc_self.trans hsub
  have ha := hsub (left_mem_Icc.mpr hab.le); have hb := hsub (right_mem_Icc.mpr hab.le)
  let c : ℝ := min (1 - a ^ 2) (1 - b ^ 2)
  have hc_pos : 0 < c := lt_min (by nlinarith [ha.1, ha.2]) (by nlinarith [hb.1, hb.2])
  have hweight_ge : ∀ ζ ∈ Ioo a b, c ^ m ≤ legendreWeight m ζ := fun ζ hζ ↦ by
    have hζ_sq : ζ ^ 2 ≤ max (a ^ 2) (b ^ 2) := by
      rcases le_total 0 ζ with h0 | h0
      · exact (sq_le_sq' (by linarith [hζ.2]) hζ.2.le).trans (le_max_right _ _)
      · have hneg : ζ ^ 2 ≤ (-a) ^ 2 := sq_le_sq' (by linarith [hζ.1]) (by linarith [hζ.1, h0])
        rw [neg_sq] at hneg; exact hneg.trans (le_max_left _ _)
    have h1 : c ≤ 1 - ζ ^ 2 := by
      rcases le_max_iff.mp hζ_sq with h | h <;>
        [exact (min_le_left _ _).trans (by linarith); exact (min_le_right _ _).trans (by linarith)]
    rw [legendreWeight_apply]
    exact pow_le_pow_left₀ hc_pos.le h1 m
  have hmeas : AEStronglyMeasurable (f : ℝ → ℝ) (volume.restrict (Ioo a b)) :=
    ((Lp.aestronglyMeasurable f).mono_ac
      (volume_restrict_absolutelyContinuous_legendreMeasure m)).mono_measure
      (Measure.restrict_mono hIoo le_rfl)
  rw [MemLp, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top two_ne_zero ENNReal.ofNat_ne_top hmeas,
    ENNReal.toReal_ofNat]
  have hcm_pos : (0 : ℝ≥0∞) < ENNReal.ofReal (c ^ m) := ENNReal.ofReal_pos.mpr (pow_pos hc_pos m)
  have hmul : ENNReal.ofReal (c ^ m) * ∫⁻ ζ in Ioo a b, ‖f ζ‖ₑ ^ (2 : ℝ) ∂volume < ⊤ := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hle1 : ∫⁻ ζ in Ioo a b, ENNReal.ofReal (c ^ m) * ‖f ζ‖ₑ ^ (2 : ℝ) ∂volume ≤
        ∫⁻ ζ in Ioo (-1 : ℝ) 1,
          ENNReal.ofReal (legendreWeight m ζ) * ‖f ζ‖ₑ ^ (2 : ℝ) ∂volume :=
      (setLIntegral_mono' measurableSet_Ioo fun ζ hζ ↦ mul_le_mul_of_nonneg_right
        (ENNReal.ofReal_le_ofReal (hweight_ge ζ hζ)) zero_le).trans
        (lintegral_mono' (Measure.restrict_mono hIoo le_rfl) le_rfl)
    have hle2 : ∫⁻ ζ in Ioo (-1 : ℝ) 1,
        ENNReal.ofReal (legendreWeight m ζ) * ‖f ζ‖ₑ ^ (2 : ℝ) ∂volume =
        eLpNorm f 2 (legendreMeasure m) ^ (2 : ℝ) := by
      have hμ := congrArg (fun μ ↦ ∫⁻ ζ, ‖f ζ‖ₑ ^ (2 : ℝ) ∂μ) (legendreMeasure_def m)
      have hset := (setLIntegral_weightedLebesgue
        (continuous_legendreWeight m).measurable.aemeasurable
        (fun ζ ↦ ‖f ζ‖ₑ ^ (2 : ℝ)) (Ioo (-1 : ℝ) 1)).symm
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
          (Lp.aestronglyMeasurable f), ENNReal.toReal_ofNat, one_div,
        ← ENNReal.rpow_mul, show (2 : ℝ)⁻¹ * 2 = 1 by norm_num, ENNReal.rpow_one]
      exact hset.trans hμ.symm
    exact hle1.trans_lt (hle2 ▸ ENNReal.rpow_lt_top_of_nonneg (by positivity) (Lp.eLpNorm_ne_top f))
  exact lt_top_iff_ne_top.mpr fun htop ↦ hmul.ne (by rw [htop, ENNReal.mul_top hcm_pos.ne'])

private def toW1pOnFun {k : ℕ} (j : Fin (k + 1)) {a b : ℝ} (hab : a < b)
    (hsub : Icc a b ⊆ Ioo (-1 : ℝ) 1) (u : LegendreH (k + 1)) :
    W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2 :=
  let hval := memLp_restrict_Ioo_of_mem_legendreMeasure hab hsub (deriv j.castSucc u)
  let hder := memLp_restrict_Ioo_of_mem_legendreMeasure hab hsub (deriv j.succ u)
  TauCeti.W1p.mk (hval.toLp _) (hder.toLp _) <| by
    have hw := (hasWeakLineDerivOn_deriv u j).mono
      (Ω' := ⟨Ioo a b, isOpen_Ioo⟩) (Ioo_subset_Icc_self.trans hsub)
    have hw' : HasWeakFDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ (deriv j.castSucc u)
        (fun x ↦ innerSL ℝ (deriv j.succ u x)) := by
      rw [hasWeakFDerivOn_iff]; intro v
      simpa [Pi.smul_def, smul_eq_mul, real_inner_comm, mul_comm] using hw.smul_direction v
    exact (hw'.congr_ae hval.coeFn_toLp.symm).congr_ae_deriv
      (hder.coeFn_toLp.mono fun _ hx ↦ congrArg (innerSL ℝ) hx.symm)

private lemma value_toW1pOnFun_ae {k : ℕ} (j : Fin (k + 1)) {a b : ℝ} (hab : a < b)
    (hsub : Icc a b ⊆ Ioo (-1 : ℝ) 1) (u : LegendreH (k + 1)) :
    ⇑(W1p.value (toW1pOnFun j hab hsub u)) =ᵐ[volume.restrict (Ioo a b)]
      ⇑(deriv j.castSucc u) := by
  dsimp [toW1pOnFun]; rw [W1p.value_mk]
  exact (memLp_restrict_Ioo_of_mem_legendreMeasure hab hsub (deriv j.castSucc u)).coeFn_toLp

private lemma gradient_toW1pOnFun_ae {k : ℕ} (j : Fin (k + 1)) {a b : ℝ} (hab : a < b)
    (hsub : Icc a b ⊆ Ioo (-1 : ℝ) 1) (u : LegendreH (k + 1)) :
    ⇑(W1p.gradient (toW1pOnFun j hab hsub u)) =ᵐ[volume.restrict (Ioo a b)] ⇑(deriv j.succ u) := by
  dsimp [toW1pOnFun]; rw [W1p.gradient_mk]
  exact (memLp_restrict_Ioo_of_mem_legendreMeasure hab hsub (deriv j.succ u)).coeFn_toLp

private def toW1pOn {k : ℕ} (j : Fin (k + 1)) {a b : ℝ} (hab : a < b)
    (hsub : Icc a b ⊆ Ioo (-1 : ℝ) 1) :
    LegendreH (k + 1) →ₗ[ℝ] W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2 where
  toFun := toW1pOnFun j hab hsub
  map_add' u v := by
    apply TauCeti.W1p.ext_value; refine Lp.ext ?_
    have h0 := (ae_legendreMeasure_iff j.castSucc.val).mp
      (Lp.coeFn_add (deriv j.castSucc u) (deriv j.castSucc v))
    rw [← deriv_add] at h0
    filter_upwards [value_toW1pOnFun_ae j hab hsub (u + v),
      W1p.value_add_ae (toW1pOnFun j hab hsub u) (toW1pOnFun j hab hsub v),
      value_toW1pOnFun_ae j hab hsub u, value_toW1pOnFun_ae j hab hsub v,
      ae_mono (Measure.restrict_mono (Ioo_subset_Icc_self.trans hsub) le_rfl) h0]
      with x h1 h2 h3 h4 h5
    simp only [h1, h2, Pi.add_apply, h3, h4, h5]
  map_smul' c u := by
    apply TauCeti.W1p.ext_value; refine Lp.ext ?_
    have h0 := (ae_legendreMeasure_iff j.castSucc.val).mp
      (Lp.coeFn_smul c (deriv j.castSucc u))
    rw [← deriv_smul] at h0
    filter_upwards [value_toW1pOnFun_ae j hab hsub (c • u),
      W1p.value_smul_ae c (toW1pOnFun j hab hsub u),
      value_toW1pOnFun_ae j hab hsub u,
      ae_mono (Measure.restrict_mono (Ioo_subset_Icc_self.trans hsub) le_rfl) h0]
      with x h1 h2 h3 h4
    simp only [h1, h2, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, h3, h4]

private lemma value_toW1pOn_ae {k : ℕ} (j : Fin (k + 1)) {a b : ℝ} (hab : a < b)
    (hsub : Icc a b ⊆ Ioo (-1 : ℝ) 1) (u : LegendreH (k + 1)) :
    ⇑(W1p.value (toW1pOn j hab hsub u)) =ᵐ[volume.restrict (Ioo a b)] ⇑(deriv j.castSucc u) :=
  value_toW1pOnFun_ae j hab hsub u

private lemma gradient_toW1pOn_ae {k : ℕ} (j : Fin (k + 1)) {a b : ℝ} (hab : a < b)
    (hsub : Icc a b ⊆ Ioo (-1 : ℝ) 1) (u : LegendreH (k + 1)) :
    ⇑(W1p.gradient (toW1pOn j hab hsub u)) =ᵐ[volume.restrict (Ioo a b)] ⇑(deriv j.succ u) :=
  gradient_toW1pOnFun_ae j hab hsub u

private def repOn {k : ℕ} (j : Fin (k + 1)) {a b : ℝ} (hab : a < b)
    (hsub : Icc a b ⊆ Ioo (-1 : ℝ) 1) : LegendreH (k + 1) →ₗ[ℝ] C(Icc a b, ℝ) :=
  (W1p.intervalRepresentativeL (p := 2) hab).toLinearMap.comp (toW1pOn j hab hsub)

private lemma repOn_agree {k : ℕ} (j : Fin (k + 1)) {a₁ b₁ a₂ b₂ : ℝ}
    (hab₁ : a₁ < b₁) (hab₂ : a₂ < b₂)
    (hsub₁ : Icc a₁ b₁ ⊆ Ioo (-1 : ℝ) 1) (hsub₂ : Icc a₂ b₂ ⊆ Ioo (-1 : ℝ) 1)
    (u : LegendreH (k + 1)) {ζ : ℝ} (hζ₁ : ζ ∈ Icc a₁ b₁) (hζ₂ : ζ ∈ Icc a₂ b₂) :
    repOn j hab₁ hsub₁ u ⟨ζ, hζ₁⟩ = repOn j hab₂ hsub₂ u ⟨ζ, hζ₂⟩ := by
  let a := min a₁ a₂; let b := max b₁ b₂
  have hab : a < b := (min_le_left a₁ a₂).trans_lt (hab₁.trans_le (le_max_left b₁ b₂))
  have hsub : Icc a b ⊆ Ioo (-1 : ℝ) 1 := fun x hx ↦
    ⟨(lt_min (hsub₁ (left_mem_Icc.mpr hab₁.le)).1
      (hsub₂ (left_mem_Icc.mpr hab₂.le)).1).trans_le hx.1,
     hx.2.trans_lt (max_lt (hsub₁ (right_mem_Icc.mpr hab₁.le)).2
      (hsub₂ (right_mem_Icc.mpr hab₂.le)).2)⟩
  let W := repOn j hab hsub u
  have hae := (W1p.value_ae_eq_intervalRepresentativeL hab (toW1pOn j hab hsub u)).symm.trans
    (value_toW1pOn_ae j hab hsub u)
  have hrestrict : ∀ {a' b' : ℝ} (hab' : a' < b') (hsub' : Icc a' b' ⊆ Ioo (-1 : ℝ) 1)
      (hIcc' : Icc a' b' ⊆ Icc a b) (hIoo' : Ioo a' b' ⊆ Ioo a b),
      repOn j hab' hsub' u =
        ⟨fun x ↦ W ⟨x.1, hIcc' x.2⟩, W.continuous.comp (continuous_subtype_val.subtype_mk _)⟩ := by
    intro a' b' hab' hsub' hIcc' hIoo'
    refine (W1p.intervalRepresentativeL_eq_iff hab' _ _).2 ?_
    have hae' := (value_toW1pOn_ae j hab' hsub' u).trans
      (ae_mono (Measure.restrict_mono hIoo' le_rfl) hae.symm)
    filter_upwards [hae', ae_restrict_mem measurableSet_Ioo] with x hx hxI
    have hp := projIcc_of_mem hab.le (hIcc' (Ioo_subset_Icc_self hxI))
    have hp' := projIcc_of_mem hab'.le (Ioo_subset_Icc_self hxI)
    change ⇑(W1p.value (toW1pOn j hab' hsub' u)) x =
      W ⟨(projIcc a' b' hab'.le x : ℝ), hIcc' (projIcc a' b' hab'.le x).2⟩
    change _ = W (projIcc a b hab.le x) at hx
    rw [hx]; congr 1; exact Subtype.ext (by rw [congrArg Subtype.val hp, congrArg Subtype.val hp'])
  rw [hrestrict hab₁ hsub₁ (Icc_subset_Icc (min_le_left _ _) (le_max_left _ _))
      (Ioo_subset_Ioo (min_le_left _ _) (le_max_left _ _)),
    hrestrict hab₂ hsub₂ (Icc_subset_Icc (min_le_right _ _) (le_max_right _ _))
      (Ioo_subset_Ioo (min_le_right _ _) (le_max_right _ _))]; rfl

private def legLeft (n : ℕ) : ℝ := -(1 - 1 / ((n : ℝ) + 2))

private def legRight (n : ℕ) : ℝ := 1 - 1 / ((n : ℝ) + 2)

private def legIndex (ζ : ℝ) : ℕ := Nat.floor (1 / (1 - |ζ|))

private lemma legLeft_lt_legRight (n : ℕ) : legLeft n < legRight n := by
  have h : 1 / ((n : ℝ) + 2) ≤ 1 / 2 := by
    rw [one_div, one_div]; exact inv_anti₀ (by positivity) (by linarith [n.cast_nonneg (α := ℝ)])
  dsimp only [legLeft, legRight]; linarith

private lemma legIcc_subset (n : ℕ) : Icc (legLeft n) (legRight n) ⊆ Ioo (-1 : ℝ) 1 := by
  have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
  dsimp only [legLeft, legRight]; exact fun _ hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩

private lemma mem_legIoo_self {ζ : ℝ} (hζ : ζ ∈ Ioo (-1 : ℝ) 1) :
    ζ ∈ Ioo (legLeft (legIndex ζ)) (legRight (legIndex ζ)) := by
  have h1m : 0 < 1 - |ζ| := sub_pos.mpr (abs_lt.mpr hζ)
  have hlt : 1 / (1 - |ζ|) < (legIndex ζ : ℝ) + 2 := by
    dsimp only [legIndex]; linarith [Nat.lt_floor_add_one (1 / (1 - |ζ|))]
  have hinv : 1 / ((legIndex ζ : ℝ) + 2) < 1 - |ζ| := by
    rw [one_div_lt (by positivity) h1m]; simpa only [one_div] using hlt
  exact abs_lt.mp (by linarith : |ζ| < 1 - 1 / ((legIndex ζ : ℝ) + 2))

private lemma iUnion_legIoo : (⋃ n : ℕ, Ioo (legLeft n) (legRight n)) = Ioo (-1 : ℝ) 1 :=
  Subset.antisymm (iUnion_subset fun n ↦ Ioo_subset_Icc_self.trans (legIcc_subset n))
    fun _ hζ ↦ mem_iUnion.mpr ⟨legIndex _, mem_legIoo_self hζ⟩

private lemma exists_Icc_mem_subset_Ioo {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    ∃ a b : ℝ, a < x ∧ x < b ∧ Icc a b ⊆ Ioo (-1 : ℝ) 1 := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_Ioo x hx
  refine ⟨x - r / 2, x + r / 2, by linarith, by linarith, fun t ht ↦ hball ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2]

private def gluedRep {k : ℕ} (j : Fin (k + 1)) (u : LegendreH (k + 1)) (ζ : ℝ) : ℝ :=
  if hζ : ζ ∈ Ioo (-1 : ℝ) 1 then
    repOn j (legLeft_lt_legRight (legIndex ζ)) (legIcc_subset (legIndex ζ)) u
      ⟨ζ, Ioo_subset_Icc_self (mem_legIoo_self hζ)⟩
  else 0

private lemma gluedRep_eq_repOn {k : ℕ} (j : Fin (k + 1)) {a b : ℝ} (hab : a < b)
    (hsub : Icc a b ⊆ Ioo (-1 : ℝ) 1) (u : LegendreH (k + 1)) {ζ : ℝ} (hζ : ζ ∈ Icc a b) :
    gluedRep j u ζ = repOn j hab hsub u ⟨ζ, hζ⟩ := by
  dsimp only [gluedRep]; split_ifs with h
  · exact repOn_agree j _ hab _ hsub u _ hζ
  · exact absurd (hsub hζ) h

private lemma gluedRep_locallyACOn {k : ℕ} (j : Fin (k + 1)) (u : LegendreH (k + 1)) :
    LocallyACOn ⟨Ioo (-1 : ℝ) 1, isOpen_Ioo⟩ (gluedRep j u) := by
  rw [locallyACOn_def]; intro a b hab hsub
  refine (W1p.absolutelyContinuousOnInterval_intervalRepresentativeL (p := 2) hab
    (toW1pOn j hab hsub u)).congr fun ζ hζ ↦ ?_
  rw [uIcc_of_le hab.le] at hζ
  rw [gluedRep_eq_repOn j hab hsub u hζ]
  dsimp only; rw [projIcc_of_mem hab.le hζ]; rfl

private lemma gluedRep_ae_eq {k : ℕ} (j : Fin (k + 1)) (u : LegendreH (k + 1)) :
    gluedRep j u =ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)] ⇑(deriv j.castSucc u) := by
  rw [← iUnion_legIoo, EventuallyEq, ae_restrict_iUnion_iff]; intro n
  have h1 := (W1p.value_ae_eq_intervalRepresentativeL (legLeft_lt_legRight n)
    (toW1pOn j (legLeft_lt_legRight n) (legIcc_subset n) u)).symm.trans
    (value_toW1pOn_ae j (legLeft_lt_legRight n) (legIcc_subset n) u)
  filter_upwards [h1, ae_restrict_mem measurableSet_Ioo] with ζ hζ hn
  rw [gluedRep_eq_repOn j (legLeft_lt_legRight n) (legIcc_subset n) u (Ioo_subset_Icc_self hn)]
  simpa [repOn, projIcc_of_mem (legLeft_lt_legRight n).le (Ioo_subset_Icc_self hn)] using hζ

private lemma hasDerivAt_gluedRep {k : ℕ} {j : ℕ} (hj : j + 1 < k + 1)
    (u : LegendreH (k + 1)) {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (gluedRep ⟨j, by omega⟩ u) (gluedRep ⟨j + 1, hj⟩ u t) t := by
  obtain ⟨a, b, hat, htb, hsub⟩ := exists_Icc_mem_subset_Ioo ht
  have hab : a < b := hat.trans htb
  let j₀ : Fin (k + 1) := ⟨j, by omega⟩; let j₁ : Fin (k + 1) := ⟨j + 1, hj⟩
  have hcont_Ioo : ContinuousOn (gluedRep j₁ u) (Ioo (-1 : ℝ) 1) :=
    (gluedRep_locallyACOn j₁ u).continuousOn
  have hint : IntervalIntegrable (gluedRep j₁ u) volume a b :=
    (hcont_Ioo.mono hsub).intervalIntegrable_of_Icc hab.le
  have hftc : ∀ s ∈ Ioo a b, gluedRep j₀ u s =
      gluedRep j₀ u a + ∫ r in a..s, gluedRep j₁ u r := fun s hs ↦ by
    have h_int := W1p.integral_gradient_eq_intervalRepresentativeL_sub hab (toW1pOn j₀ hab hsub u)
      ⟨a, left_mem_Icc.mpr hab.le⟩ ⟨s, Ioo_subset_Icc_self hs⟩
    have hcongr : ∫ r in a..s, W1p.gradient (toW1pOn j₀ hab hsub u) r =
        ∫ r in a..s, gluedRep j₁ u r := by
      refine intervalIntegral.integral_congr_ae ?_
      have hgrad := gradient_toW1pOn_ae j₀ hab hsub u
      rw [show j₀.succ = j₁.castSucc from Fin.ext rfl] at hgrad
      have hsub_grad : ⇑(W1p.gradient (toW1pOn j₀ hab hsub u)) =ᵐ[volume.restrict (Ioo a b)]
          gluedRep j₁ u :=
        Filter.EventuallyEq.trans hgrad (Filter.EventuallyEq.symm
          (ae_mono (Measure.restrict_mono (Ioo_subset_Icc_self.trans hsub) le_rfl)
            (gluedRep_ae_eq j₁ u)))
      filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp hsub_grad, volume.ae_ne s]
        with r hr hne hmem
      rw [uIoc_of_le hs.1.le] at hmem
      exact hr ⟨hmem.1, (lt_of_le_of_ne hmem.2 hne).trans hs.2⟩
    rw [hcongr] at h_int
    change _ = repOn j₀ hab hsub u ⟨s, Ioo_subset_Icc_self hs⟩ -
      repOn j₀ hab hsub u ⟨a, left_mem_Icc.mpr hab.le⟩ at h_int
    rw [← gluedRep_eq_repOn j₀ hab hsub u (Ioo_subset_Icc_self hs),
      ← gluedRep_eq_repOn j₀ hab hsub u (left_mem_Icc.mpr hab.le)] at h_int
    linarith
  have ht_ab : t ∈ Icc a b := Ioo_subset_Icc_self ⟨hat, htb⟩
  have hd_int := intervalIntegral.integral_hasDerivAt_right
    (hint.mono_set (uIcc_subset_uIcc_left (Icc_subset_uIcc ht_ab)))
    (hcont_Ioo.stronglyMeasurableAtFilter isOpen_Ioo t ht)
    (hcont_Ioo.continuousAt (isOpen_Ioo.mem_nhds ht))
  exact (hd_int.const_add (gluedRep j₀ u a)).congr_of_eventuallyEq
    ((isOpen_Ioo.eventually_mem ⟨hat, htb⟩).mono fun s hs ↦ hftc s hs)

/-- Canonical $\mathrm{AC}_{\mathrm{loc}}^{k-1}((-1, 1))$ representative of `u : LegendreH (k + 1)`,
equal to `0` outside `(-1, 1)`. -/
def acRep {k : ℕ} (u : LegendreH (k + 1)) : ℝ → ℝ := gluedRep 0 u

private lemma acRep_eq_repOn {k : ℕ} (u : LegendreH (k + 1)) {ζ : ℝ} (hζ : ζ ∈ Ioo (-1 : ℝ) 1) :
    acRep u ζ = repOn 0 (legLeft_lt_legRight (legIndex ζ)) (legIcc_subset (legIndex ζ)) u
      ⟨ζ, Ioo_subset_Icc_self (mem_legIoo_self hζ)⟩ := by
  dsimp only [acRep, gluedRep]; split_ifs; rfl

private lemma iteratedDeriv_acRep_eqOn {k : ℕ} (u : LegendreH (k + 1)) :
    ∀ (j : ℕ) (hj : j ≤ k),
      Set.EqOn (iteratedDeriv j (acRep u)) (gluedRep ⟨j, Nat.lt_succ_of_le hj⟩ u) (Ioo (-1 : ℝ) 1)
  | 0, _ => fun _ _ ↦ rfl
  | j + 1, hj => fun t ht ↦ by
    have heq := iteratedDeriv_acRep_eqOn u j (Nat.le_of_succ_le hj)
    rw [iteratedDeriv_succ, (heq.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht)).deriv_eq]
    exact (hasDerivAt_gluedRep (Nat.lt_succ_of_le hj) u ht).deriv

/-- `acRep u` is `IteratedLocallyAC` of order `k` on `(-1, 1)`. -/
theorem iteratedLocallyAC_acRep {k : ℕ} (u : LegendreH (k + 1)) :
    IteratedLocallyAC ⟨Ioo (-1 : ℝ) 1, isOpen_Ioo⟩ k (acRep u) := by
  have hrec : ∀ (m : ℕ) (hm : m ≤ k),
      IteratedLocallyAC ⟨Ioo (-1 : ℝ) 1, isOpen_Ioo⟩ m (acRep u) := by
    intro m; induction m with
    | zero =>
      intro hm; exact (iteratedLocallyAC_zero _ _).mpr <|
        (gluedRep_locallyACOn ⟨0, Nat.lt_succ_of_le hm⟩ u).congr
          (iteratedDeriv_acRep_eqOn u 0 hm).symm
    | succ m ih =>
      intro hm; rw [iteratedLocallyAC_succ]
      exact ⟨ih (Nat.le_of_succ_le hm),
        (gluedRep_locallyACOn ⟨m + 1, Nat.lt_succ_of_le hm⟩ u).congr
          (iteratedDeriv_acRep_eqOn u (m + 1) hm).symm⟩
  exact hrec k le_rfl

private lemma coe_deriv_congr_rep {k : ℕ} {j₁ j₂ : Fin (k + 1)} (hj : j₁ = j₂)
    (u : LegendreH k) : (deriv j₁ u : ℝ → ℝ) = deriv j₂ u := by subst hj; rfl

/-- Iterated derivatives of `acRep u` agree a.e. on `(-1, 1)` with `deriv j u`. -/
theorem iteratedDeriv_acRep_ae {k : ℕ} (u : LegendreH (k + 1)) (j : Fin (k + 2)) :
    iteratedDeriv j.val (acRep u) =ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)] ⇑(deriv j u) := by
  rcases Nat.le_or_eq_of_le_succ (Nat.le_of_lt_succ j.isLt) with hjk | hj_top
  · filter_upwards [ae_restrict_mem measurableSet_Ioo,
      gluedRep_ae_eq ⟨j.val, Nat.lt_succ_of_le hjk⟩ u] with ζ hζ hg
    have hj_eq : (⟨j.val, Nat.lt_succ_of_le hjk⟩ : Fin (k + 1)).castSucc = j := Fin.ext rfl
    rw [iteratedDeriv_acRep_eqOn u j.val hjk hζ, hg, coe_deriv_congr_rep hj_eq u]
  · have hlast : j = Fin.last (k + 1) := Fin.ext hj_top
    subst hlast
    have hweak1 : HasWeakLineDerivOn volume ⟨Ioo (-1 : ℝ) 1, isOpen_Ioo⟩
        (gluedRep (Fin.last k) u) (iteratedDeriv (k + 1) (acRep u)) 1 := by
      refine (gluedRep_locallyACOn (Fin.last k) u).hasWeakLineDerivOn.congr_ae_deriv
        ((ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun t ht ↦ ?_))
      rw [iteratedDeriv_succ]
      exact ((iteratedDeriv_acRep_eqOn u k le_rfl).eventuallyEq_of_mem
        (isOpen_Ioo.mem_nhds ht)).deriv_eq.symm
    have hweak2 : HasWeakLineDerivOn volume ⟨Ioo (-1 : ℝ) 1, isOpen_Ioo⟩
        (gluedRep (Fin.last k) u) (deriv (Fin.last (k + 1)) u) 1 :=
      (hasWeakLineDerivOn_deriv u (Fin.last k)).congr_ae (gluedRep_ae_eq (Fin.last k) u).symm
    exact hweak1.ae_eq hweak2

/-- Every derivative of `acRep u` of order `j ≤ k` is continuous on `(-1, 1)`. -/
theorem continuousOn_iteratedDeriv_acRep {k : ℕ} (u : LegendreH (k + 1)) {j : ℕ}
    (hj : j ≤ k) : ContinuousOn (iteratedDeriv j (acRep u)) (Ioo (-1 : ℝ) 1) :=
  ((iteratedLocallyAC_acRep u).locallyACOn_iteratedDeriv hj).continuousOn

/-- `acRep u` is `C^k` on `(-1, 1)` for `u : LegendreH (k + 1)`. -/
theorem contDiffOn_acRep {k : ℕ} (u : LegendreH (k + 1)) :
    ContDiffOn ℝ k (acRep u) (Ioo (-1 : ℝ) 1) :=
  contDiffOn_of_iteratedLocallyAC (iteratedLocallyAC_acRep u)

/-- `acRep u` vanishes outside `(-1, 1)`. -/
@[simp, grind =] theorem acRep_eq_zero_of_notMem {k : ℕ} (u : LegendreH (k + 1)) {ζ : ℝ}
    (hζ : ζ ∉ Ioo (-1 : ℝ) 1) : acRep u ζ = 0 := by
  dsimp only [acRep, gluedRep]; simp [hζ]

/-- `acRep 0 = 0`. -/
@[simp] theorem acRep_zero {k : ℕ} : acRep (0 : LegendreH (k + 1)) = 0 := by
  ext ζ; by_cases hζ : ζ ∈ Ioo (-1 : ℝ) 1
  · simp only [Pi.zero_apply, acRep_eq_repOn _ hζ, map_zero, ContinuousMap.zero_apply]
  · simp [acRep_eq_zero_of_notMem _ hζ]

/-- Additivity of `LegendreSobolev.acRep`. -/
theorem acRep_add {k : ℕ} (u v : LegendreH (k + 1)) : acRep (u + v) = acRep u + acRep v := by
  ext ζ; by_cases hζ : ζ ∈ Ioo (-1 : ℝ) 1
  · simp only [Pi.add_apply, acRep_eq_repOn _ hζ, map_add, ContinuousMap.add_apply]
  · simp [acRep_eq_zero_of_notMem _ hζ]

/-- Negation of `LegendreSobolev.acRep`. -/
theorem acRep_neg {k : ℕ} (u : LegendreH (k + 1)) : acRep (-u) = -acRep u := by
  ext ζ; by_cases hζ : ζ ∈ Ioo (-1 : ℝ) 1
  · simp only [Pi.neg_apply, acRep_eq_repOn _ hζ, map_neg, ContinuousMap.neg_apply]
  · simp [acRep_eq_zero_of_notMem _ hζ]

/-- Subtraction of `LegendreSobolev.acRep`. -/
theorem acRep_sub {k : ℕ} (u v : LegendreH (k + 1)) : acRep (u - v) = acRep u - acRep v := by
  rw [sub_eq_add_neg, acRep_add, acRep_neg, sub_eq_add_neg]

/-- Scalar homogeneity of `LegendreSobolev.acRep`. -/
theorem acRep_smul {k : ℕ} (c : ℝ) (u : LegendreH (k + 1)) : acRep (c • u) = c • acRep u := by
  ext ζ; by_cases hζ : ζ ∈ Ioo (-1 : ℝ) 1
  · simp only [Pi.smul_apply, smul_eq_mul, acRep_eq_repOn _ hζ, map_smul,
      ContinuousMap.smul_apply]
  · simp [acRep_eq_zero_of_notMem _ hζ]

end Representatives

section Constructors

private def mkOfChain {k : ℕ} (f : ℝ → ℝ)
    (hmem : ∀ j : Fin (k + 1), MemLp (iteratedDeriv j.val f) 2 (legendreMeasure j.val))
    (hw : ∀ j : Fin k, HasWeakLineDerivOn volume ⟨Ioo (-1 : ℝ) 1, isOpen_Ioo⟩
      (iteratedDeriv j.castSucc.val f) (iteratedDeriv j.succ.val f) 1) : LegendreH k :=
  mk (fun j ↦ (hmem j).toLp (iteratedDeriv j.val f)) fun j ↦
    ((hw j).congr_ae (EventuallyEq.symm ((ae_legendreMeasure_iff j.castSucc.val).mp
      (hmem j.castSucc).coeFn_toLp))).congr_ae_deriv
      (EventuallyEq.symm ((ae_legendreMeasure_iff j.succ.val).mp (hmem j.succ).coeFn_toLp))

private lemma deriv_mkOfChain_ae {k : ℕ} (f : ℝ → ℝ)
    (hmem : ∀ j : Fin (k + 1), MemLp (iteratedDeriv j.val f) 2 (legendreMeasure j.val))
    (hw : ∀ j : Fin k, HasWeakLineDerivOn volume ⟨Ioo (-1 : ℝ) 1, isOpen_Ioo⟩
      (iteratedDeriv j.castSucc.val f) (iteratedDeriv j.succ.val f) 1)
    (j : Fin (k + 1)) :
    ⇑(deriv j (mkOfChain f hmem hw)) =ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)]
      iteratedDeriv j.val f := by
  rw [mkOfChain, deriv_mk]
  exact (ae_legendreMeasure_iff j.val).mp (hmem j).coeFn_toLp

/-- Constructor of `LegendreH (k + 1)` from an `IteratedLocallyAC` function with weighted $L^2$
derivatives. -/
def ofIteratedLocallyAC {k : ℕ} {f : ℝ → ℝ}
    (hf : IteratedLocallyAC ⟨Ioo (-1 : ℝ) 1, isOpen_Ioo⟩ k f)
    (hmem : ∀ j : Fin (k + 2), MemLp (iteratedDeriv j.val f) 2 (legendreMeasure j.val)) :
    LegendreH (k + 1) :=
  mkOfChain f hmem fun j ↦ by
    rw [Fin.val_castSucc, Fin.val_succ, iteratedDeriv_succ]
    exact (hf.locallyACOn_iteratedDeriv (Nat.le_of_lt_succ j.isLt)).hasWeakLineDerivOn

/-- Derivative components of `ofIteratedLocallyAC hf hmem`. -/
theorem deriv_ofIteratedLocallyAC_ae {k : ℕ} {f : ℝ → ℝ}
    (hf : IteratedLocallyAC ⟨Ioo (-1 : ℝ) 1, isOpen_Ioo⟩ k f)
    (hmem : ∀ j : Fin (k + 2), MemLp (iteratedDeriv j.val f) 2 (legendreMeasure j.val))
    (j : Fin (k + 2)) :
    ⇑(deriv j (ofIteratedLocallyAC hf hmem)) =ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)]
      iteratedDeriv j.val f :=
  deriv_mkOfChain_ae f hmem _ j

/-- Value component of `ofIteratedLocallyAC hf hmem`. -/
theorem value_ofIteratedLocallyAC_ae {k : ℕ} {f : ℝ → ℝ}
    (hf : IteratedLocallyAC ⟨Ioo (-1 : ℝ) 1, isOpen_Ioo⟩ k f)
    (hmem : ∀ j : Fin (k + 2), MemLp (iteratedDeriv j.val f) 2 (legendreMeasure j.val)) :
    ⇑(value (ofIteratedLocallyAC hf hmem)) =ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)] f :=
  (value_ae_eq_deriv_zero _).trans <| by
    simpa only [Fin.val_zero, iteratedDeriv_zero] using deriv_ofIteratedLocallyAC_ae hf hmem 0

private lemma iteratedDerivWithin_eq_iteratedDeriv_Ioo {U s : Set ℝ} (hU : IsOpen U) (hUs : U ⊆ s)
    (f : ℝ → ℝ) : ∀ n : ℕ, Set.EqOn (iteratedDerivWithin n f s) (iteratedDeriv n f) U
  | 0 => fun _ _ ↦ by simp
  | n + 1 => fun x hx ↦ by
    rw [iteratedDerivWithin_succ, iteratedDeriv_succ,
      derivWithin_of_mem_nhds (mem_nhds_iff.mpr ⟨U, hUs, hU, hx⟩)]
    exact Filter.EventuallyEq.deriv_eq
      ((iteratedDerivWithin_eq_iteratedDeriv_Ioo hU hUs f n).eventuallyEq_of_mem (hU.mem_nhds hx))

private lemma contDiffOn_one_iteratedDeriv_Ioo :
    ∀ (m : ℕ) {f : ℝ → ℝ}, ContDiffOn ℝ ((m + 1 : ℕ) : ℕ∞ω) f (Ioo (-1 : ℝ) 1) →
      ContDiffOn ℝ 1 (iteratedDeriv m f) (Ioo (-1 : ℝ) 1)
  | 0, _, hf => by simpa using hf
  | m + 1, f, hf => by
    have hdw : ContDiffOn ℝ ((m + 1 : ℕ) : ℕ∞ω) (derivWithin f (Ioo (-1 : ℝ) 1))
        (Ioo (-1 : ℝ) 1) := by
      have := hf.derivWithin (m := ((m + 1 : ℕ) : ℕ∞ω)) isOpen_Ioo.uniqueDiffOn (by norm_cast)
      simpa [Nat.cast_add, Nat.cast_one] using this
    have hd : ContDiffOn ℝ ((m + 1 : ℕ) : ℕ∞ω) (_root_.deriv f) (Ioo (-1 : ℝ) 1) :=
      hdw.congr fun x hx ↦ by
        simpa using (iteratedDerivWithin_eq_iteratedDeriv_Ioo isOpen_Ioo Subset.rfl f 1 hx).symm
    simpa only [← iteratedDeriv_succ'] using contDiffOn_one_iteratedDeriv_Ioo m hd

private lemma memLp_of_contDiffOn_Icc {k : ℕ} {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ k f (Icc (-1 : ℝ) 1)) (j : Fin (k + 1)) :
    MemLp (iteratedDeriv j.val f) 2 (legendreMeasure j.val) := by
  have hcont_within :
      ContinuousOn (iteratedDerivWithin j.val f (Icc (-1 : ℝ) 1)) (Icc (-1 : ℝ) 1) :=
    hf.continuousOn_iteratedDerivWithin (by exact_mod_cast Nat.le_of_lt_succ j.isLt)
      (uniqueDiffOn_Icc (by norm_num))
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_within
  have heq := iteratedDerivWithin_eq_iteratedDeriv_Ioo
    (U := Ioo (-1 : ℝ) 1) (s := Icc (-1 : ℝ) 1) isOpen_Ioo Ioo_subset_Icc_self f j.val
  have hcont_Ioo : ContinuousOn (iteratedDeriv j.val f) (Ioo (-1 : ℝ) 1) :=
    (hcont_within.mono Ioo_subset_Icc_self).congr fun _ hζ ↦ (heq hζ).symm
  refine memLp_legendreMeasure_of_bound j.val (hcont_Ioo.aestronglyMeasurable measurableSet_Ioo)
    (C := C) fun ζ hζ ↦ ?_
  rw [← heq hζ]; exact hC ζ (Ioo_subset_Icc_self hζ)

/-- Constructor of `LegendreH k` from any `C^k` function on `[-1, 1]`. -/
def ofContDiffOn (k : ℕ) {f : ℝ → ℝ} (hf : ContDiffOn ℝ k f (Icc (-1 : ℝ) 1)) : LegendreH k :=
  mkOfChain f (memLp_of_contDiffOn_Icc hf) fun j ↦ by
    have hdiff : ContDiffOn ℝ ((j.val + 1 : ℕ) : ℕ∞ω) f (Ioo (-1 : ℝ) 1) :=
      (hf.mono Ioo_subset_Icc_self).of_le (by exact_mod_cast Nat.succ_le_of_lt j.isLt)
    have hac := locallyACOn_of_contDiffOn (U := ⟨Ioo (-1 : ℝ) 1, isOpen_Ioo⟩)
      (contDiffOn_one_iteratedDeriv_Ioo j.val hdiff)
    rw [Fin.val_castSucc, Fin.val_succ, iteratedDeriv_succ]
    exact hac.hasWeakLineDerivOn

/-- Derivative components of `ofContDiffOn k hf`. -/
theorem deriv_ofContDiffOn_ae (k : ℕ) {f : ℝ → ℝ} (hf : ContDiffOn ℝ k f (Icc (-1 : ℝ) 1))
    (j : Fin (k + 1)) :
    ⇑(deriv j (ofContDiffOn k hf)) =ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)]
      iteratedDeriv j.val f :=
  deriv_mkOfChain_ae f (memLp_of_contDiffOn_Icc hf) _ j

/-- Value component of `ofContDiffOn k hf`. -/
theorem value_ofContDiffOn_ae (k : ℕ) {f : ℝ → ℝ} (hf : ContDiffOn ℝ k f (Icc (-1 : ℝ) 1)) :
    ⇑(value (ofContDiffOn k hf)) =ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)] f :=
  (value_ae_eq_deriv_zero _).trans <| by
    simpa only [Fin.val_zero, iteratedDeriv_zero] using deriv_ofContDiffOn_ae k hf 0

private lemma continuousOn_eqOn_Ioo_of_ae_eq {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Ioo (-1 : ℝ) 1)) (hg : ContinuousOn g (Ioo (-1 : ℝ) 1))
    (hae : f =ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)] g) : Set.EqOn f g (Ioo (-1 : ℝ) 1) := by
  intro ζ hζ; by_contra hne
  have hcont : ContinuousAt (fun x ↦ f x - g x) ζ :=
    (hf.sub hg).continuousAt (isOpen_Ioo.mem_nhds hζ)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem (hcont.preimage_mem_nhds (isOpen_ne.mem_nhds (sub_ne_zero.mpr hne)))
      (isOpen_Ioo.mem_nhds hζ))
  have hsub : Ioo (ζ - r) (ζ + r) ⊆ {x ∈ Ioo (-1 : ℝ) 1 | f x ≠ g x} := fun x hx ↦ by
    have hmem : x ∈ (fun y ↦ f y - g y) ⁻¹' {y | y ≠ 0} ∩ Ioo (-1 : ℝ) 1 :=
      hball (Metric.mem_ball.mpr
        (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hx.1, hx.2]))
    exact ⟨hmem.2, sub_ne_zero.mp hmem.1⟩
  have hnull : volume {x ∈ Ioo (-1 : ℝ) 1 | f x ≠ g x} = 0 := by
    rw [show {x ∈ Ioo (-1 : ℝ) 1 | f x ≠ g x} = {x | f x ≠ g x} ∩ Ioo (-1 : ℝ) 1 by
        ext x; simp [and_comm],
      ← Measure.restrict_apply' measurableSet_Ioo]
    exact ae_iff.mp hae
  have hpos : 0 < volume (Ioo (ζ - r) (ζ + r)) := by
    rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (by linarith)
  exact hpos.ne' (measure_mono_null hsub hnull)

/-- On `(-1, 1)`, `acRep (ofContDiffOn (k + 1) hf)` agrees pointwise with `f`. -/
theorem acRep_ofContDiffOn_eqOn (k : ℕ) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ ((k + 1 : ℕ) : ℕ∞ω) f (Icc (-1 : ℝ) 1)) :
    Set.EqOn (acRep (ofContDiffOn (k + 1) hf)) f (Ioo (-1 : ℝ) 1) :=
  continuousOn_eqOn_Ioo_of_ae_eq (continuousOn_iteratedDeriv_acRep _ (Nat.zero_le k))
    (hf.continuousOn.mono Ioo_subset_Icc_self)
    (((iteratedDeriv_acRep_ae _ 0).trans (value_ae_eq_deriv_zero _).symm).trans
      (value_ofContDiffOn_ae (k + 1) hf))

private lemma contDiffOn_poly_eval (p : ℝ[X]) (k : ℕ) :
    ContDiffOn ℝ k (fun ζ ↦ p.eval ζ) (Icc (-1 : ℝ) 1) := by
  have h : ContDiff ℝ k (fun ζ ↦ p.eval ζ) := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simpa only [eval_add] using hp.add hq
    | monomial n a => simp only [eval_monomial]; exact contDiff_const.mul (contDiff_id.pow n)
  exact h.contDiffOn

private lemma iteratedDeriv_poly_eval (p : ℝ[X]) : ∀ j : ℕ,
    iteratedDeriv j (fun ζ ↦ p.eval ζ) = fun ζ ↦ (Polynomial.derivative^[j] p).eval ζ
  | 0 => rfl
  | j + 1 => by
    ext ζ; rw [iteratedDeriv_succ, iteratedDeriv_poly_eval p j, Function.iterate_succ_apply']
    exact ((Polynomial.derivative^[j] p).hasDerivAt ζ).deriv

/-- Linear embedding of real polynomials `ℝ[X]` into `LegendreH k`. -/
def ofPoly (k : ℕ) : ℝ[X] →ₗ[ℝ] LegendreH k where
  toFun p := ofContDiffOn k (contDiffOn_poly_eval p k)
  map_add' p q := by
    refine ext_value (Lp.ext ?_)
    have hadd : ⇑(value (ofContDiffOn k (contDiffOn_poly_eval p k) +
        ofContDiffOn k (contDiffOn_poly_eval q k))) =ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)]
        ⇑(value (ofContDiffOn k (contDiffOn_poly_eval p k))) +
        ⇑(value (ofContDiffOn k (contDiffOn_poly_eval q k))) := by
      simpa only [value_add] using Lp.coeFn_add _ _
    filter_upwards [value_ofContDiffOn_ae k (contDiffOn_poly_eval (p + q) k),
      value_ofContDiffOn_ae k (contDiffOn_poly_eval p k),
      value_ofContDiffOn_ae k (contDiffOn_poly_eval q k), hadd] with ζ h1 h2 h3 h4
    rw [h1, h4, Pi.add_apply, h2, h3, eval_add]
  map_smul' c p := by
    refine ext_value (Lp.ext ?_)
    have hsmul : ⇑(value (c • ofContDiffOn k (contDiffOn_poly_eval p k))) =ᵐ[
        volume.restrict (Ioo (-1 : ℝ) 1)]
        c • ⇑(value (ofContDiffOn k (contDiffOn_poly_eval p k))) := by
      simpa only [value_smul] using Lp.coeFn_smul c _
    filter_upwards [value_ofContDiffOn_ae k (contDiffOn_poly_eval (c • p) k),
      value_ofContDiffOn_ae k (contDiffOn_poly_eval p k), hsmul] with ζ h1 h2 h3
    simp only [RingHom.id_apply] at ⊢
    rw [h1, h3, Pi.smul_apply, h2, smul_eq_mul, eval_smul, smul_eq_mul]

/-- Derivative components of `ofPoly k p` agree a.e. on `(-1, 1)` with `(derivative^[j] p).eval`. -/
theorem deriv_ofPoly_ae (k : ℕ) (p : ℝ[X]) (j : Fin (k + 1)) :
    ⇑(deriv j (ofPoly k p)) =ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)]
      fun ζ ↦ (Polynomial.derivative^[j.val] p).eval ζ := by
  have h := deriv_ofContDiffOn_ae k (contDiffOn_poly_eval p k) j
  rwa [iteratedDeriv_poly_eval] at h

/-- Value component of `ofPoly k p` agrees a.e. on `(-1, 1)` with `p.eval`. -/
theorem value_ofPoly_ae (k : ℕ) (p : ℝ[X]) :
    ⇑(value (ofPoly k p)) =ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)] fun ζ ↦ p.eval ζ :=
  value_ofContDiffOn_ae k (contDiffOn_poly_eval p k)

/-- On `(-1, 1)`, `acRep (ofPoly (k + 1) p)` agrees pointwise with `p.eval`. -/
theorem acRep_ofPoly_eqOn (k : ℕ) (p : ℝ[X]) :
    Set.EqOn (acRep (ofPoly (k + 1) p)) (fun ζ ↦ p.eval ζ) (Ioo (-1 : ℝ) 1) :=
  acRep_ofContDiffOn_eqOn k (contDiffOn_poly_eval p (k + 1))

end Constructors

end LegendreSobolev

end
