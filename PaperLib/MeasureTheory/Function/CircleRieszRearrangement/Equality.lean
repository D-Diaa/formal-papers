module

public import PaperLib.MeasureTheory.Function.CircleRieszRearrangement.EqualMeasure

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.ContinuousPreimage
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Equality Characterization for the Circle Riesz Rearrangement Inequality

This module characterizes equality in the circle Riesz rearrangement inequality
(Burchard–Hajaiej) for `2 * π`-periodic measurable functions `f, g, h` when `g` is even and
strictly decreasing on `(0, π)` (`StrictAntiOn g (Set.Ioo 0 Real.pi)`):

$$\int_{-\pi}^{\pi} \int_{-\pi}^{\pi} f(x)\,g(x - y)\,h(y)\,dy\,dx
  = \int_{-\pi}^{\pi} \int_{-\pi}^{\pi} f^*(x)\,g(x - y)\,h^*(y)\,dy\,dx < \infty$$
if and only if either `f` is a.e. constant, or `h` is a.e. constant, or `f` and `h` are
simultaneous circle translates of their symmetric decreasing rearrangements `f*` and `h*`.

Non-vacuity and sharpness witnesses live in
`PaperLib.MeasureTheory.Function.CircleRieszRearrangement.Witnesses`.

## Main declarations

* `MeasureTheory.lintegral_circle_riesz_eq_iff`
* `MeasureTheory.lintegral_circle_riesz_eq_iff_of_periodic`
* `MeasureTheory.integral_circle_riesz_eq_iff`
-/

@[expose] public section

noncomputable section

open Filter Metric Real Set Topology
open scoped ENNReal symmDiff

namespace MeasureTheory

/-! ### Periodic Almost-Everywhere Helpers and Sufficiency -/

section Sufficiency

private lemma periodicSymmDecreasingRearr_const_ae {q : ℝ → ℝ≥0∞} {c : ℝ≥0∞}
    (hq : q =ᵐ[volume.restrict (Ioo (-π) π)] fun _ ↦ c) :
    periodicSymmDecreasingRearr q =ᵐ[volume] fun _ ↦ c := by
  rw [periodicSymmDecreasingRearr_congr_ae_Ioo hq]
  refine ae_eq_of_periodic_ae_eq_Ioo (periodicSymmDecreasingRearr_periodic _) (fun _ ↦ rfl) ?_
  refine (ae_restrict_iff' measurableSet_Ioo).2 (.of_forall fun x hx ↦ ?_)
  refine le_antisymm ?_ ?_
  · by_contra hgt; push Not at hgt
    have hlt := (lt_periodicSymmDecreasingRearr_iff_of_mem_Ioo hx).1 hgt
    simp at hlt
  · refine le_of_forall_lt fun t ht ↦ (lt_periodicSymmDecreasingRearr_iff_of_mem_Ioo hx).2 ?_
    rw [show {y : ℝ | t < c} ∩ Ioo (-π) π = Ioo (-π) π by ext y; simp [ht], Real.volume_Ioo]
    exact ENNReal.ofReal_lt_ofReal_iff (by linarith [Real.pi_pos]) |>.2
      (by linarith [abs_lt.2 hx])

private lemma lintegral_circle_eq_of_const_left {f g h : ℝ → ℝ≥0∞} {c : ℝ≥0∞}
    (hg : Measurable g) (hh : Measurable h) (hg_per : Function.Periodic g (2 * π))
    (hf_const : f =ᵐ[volume] fun _ ↦ c) :
    (∫⁻ x in Ioo (-π) π, ∫⁻ y in Ioo (-π) π, f x * g (x - y) * h y) =
      ∫⁻ x in Ioo (-π) π, ∫⁻ y in Ioo (-π) π,
        periodicSymmDecreasingRearr f x * g (x - y) * periodicSymmDecreasingRearr h y := by
  have hf_star : periodicSymmDecreasingRearr f =ᵐ[volume] fun _ ↦ c :=
    periodicSymmDecreasingRearr_const_ae (ae_restrict_of_ae hf_const)
  have heval : ∀ (u v : ℝ → ℝ≥0∞), Measurable v → u =ᵐ[volume] (fun _ ↦ c) →
      (∫⁻ x in Ioo (-π) π, ∫⁻ y in Ioo (-π) π, u x * g (x - y) * v y) =
        c * (∫⁻ x in Ioo (-π) π, g x) * ∫⁻ y in Ioo (-π) π, v y := fun u v hv hu ↦ by
    have h1 : (∫⁻ x in Ioo (-π) π, ∫⁻ y in Ioo (-π) π, u x * g (x - y) * v y) =
        ∫⁻ x in Ioo (-π) π, ∫⁻ y in Ioo (-π) π, c * g (x - y) * v y :=
      lintegral_congr_ae <| (ae_restrict_of_ae hu).mono fun x hx ↦
        lintegral_congr fun y ↦ by rw [hx]
    rw [h1, lintegral_lintegral_swap (((measurable_const.mul (hg.comp
      (measurable_fst.sub measurable_snd))).mul (hv.comp measurable_snd)).aemeasurable)]
    have hconst : ∀ y : ℝ, (∫⁻ x in Ioo (-π) π, c * g (x - y) * v y) =
        (c * ∫⁻ x in Ioo (-π) π, g x) * v y := fun y ↦ by
      have hg_sub : Measurable fun x ↦ g (x - y) := hg.comp (measurable_id.sub measurable_const)
      rw [lintegral_mul_const (f := fun x ↦ c * g (x - y)) (v y) (measurable_const.mul hg_sub),
        lintegral_const_mul _ hg_sub]
      congr 2; simpa [sub_eq_add_neg] using lintegral_Ioo_add_of_periodic hg_per (-y)
    simp_rw [hconst, lintegral_const_mul _ hv]
  have heq_h : (∫⁻ y in Ioo (-π) π, periodicSymmDecreasingRearr h y) =
      ∫⁻ y in Ioo (-π) π, h y :=
    (periodicSymmDecreasingRearr_equimeasurable_Ioo h).lintegral_eq
      (hf := (measurable_periodicSymmDecreasingRearr h).aemeasurable) (hg := hh.aemeasurable)
  rw [heval f h hh hf_const,
    heval _ (periodicSymmDecreasingRearr h) (measurable_periodicSymmDecreasingRearr h) hf_star,
    heq_h]

private lemma lintegral_circle_eq_of_const_right {f g h : ℝ → ℝ≥0∞} {c : ℝ≥0∞}
    (hf : Measurable f) (hg : Measurable g) (hh : Measurable h)
    (hg_per : Function.Periodic g (2 * π)) (hg_even : ∀ x, g (-x) = g x)
    (hh_const : h =ᵐ[volume] fun _ ↦ c) :
    (∫⁻ x in Ioo (-π) π, ∫⁻ y in Ioo (-π) π, f x * g (x - y) * h y) =
      ∫⁻ x in Ioo (-π) π, ∫⁻ y in Ioo (-π) π,
        periodicSymmDecreasingRearr f x * g (x - y) * periodicSymmDecreasingRearr h y := by
  have hswap : ∀ (u v : ℝ → ℝ≥0∞), Measurable u → Measurable v →
      (∫⁻ x in Ioo (-π) π, ∫⁻ y in Ioo (-π) π, u x * g (x - y) * v y) =
        ∫⁻ y in Ioo (-π) π, ∫⁻ x in Ioo (-π) π, v y * g (y - x) * u x := fun u v hu hv ↦ by
    rw [lintegral_lintegral_swap ((((hu.comp measurable_fst).mul (hg.comp
      (measurable_fst.sub measurable_snd))).mul (hv.comp measurable_snd)).aemeasurable)]
    refine lintegral_congr fun y ↦ lintegral_congr fun x ↦ ?_
    rw [show g (x - y) = g (y - x) by simpa [neg_sub] using hg_even (y - x)]; ring
  rw [hswap f h hf hh, hswap _ _ (measurable_periodicSymmDecreasingRearr f)
    (measurable_periodicSymmDecreasingRearr h)]
  exact lintegral_circle_eq_of_const_left hg hf hg_per hh_const

private lemma lintegral_circle_eq_of_shift {f g h : ℝ → ℝ≥0∞} {z : ℝ}
    (hg_per : Function.Periodic g (2 * π))
    (hf_shift : f =ᵐ[volume.restrict (Ioo (-π) π)]
      fun x ↦ periodicSymmDecreasingRearr f (x + z))
    (hh_shift : h =ᵐ[volume.restrict (Ioo (-π) π)]
      fun y ↦ periodicSymmDecreasingRearr h (y + z)) :
    (∫⁻ x in Ioo (-π) π, ∫⁻ y in Ioo (-π) π, f x * g (x - y) * h y) =
      ∫⁻ x in Ioo (-π) π, ∫⁻ y in Ioo (-π) π,
        periodicSymmDecreasingRearr f x * g (x - y) * periodicSymmDecreasingRearr h y := by
  have hF_per := periodicSymmDecreasingRearr_periodic f
  have hH_per := periodicSymmDecreasingRearr_periodic h
  have h1 : (∫⁻ x in Ioo (-π) π, ∫⁻ y in Ioo (-π) π, f x * g (x - y) * h y) =
      ∫⁻ x in Ioo (-π) π, ∫⁻ y in Ioo (-π) π,
        periodicSymmDecreasingRearr f (x + z) * g (x - y) *
          periodicSymmDecreasingRearr h (y + z) := by
    refine lintegral_congr_ae <| hf_shift.mono fun x hx ↦
      lintegral_congr_ae <| hh_shift.mono fun y hy ↦ ?_
    change f x * g (x - y) * h y = _; rw [hx, hy]
  have hy_eq : ∀ x : ℝ, (∫⁻ y in Ioo (-π) π,
      periodicSymmDecreasingRearr f (x + z) * g (x - y) * periodicSymmDecreasingRearr h (y + z)) =
      ∫⁻ y in Ioo (-π) π, periodicSymmDecreasingRearr f (x + z) * g (x + z - y) *
        periodicSymmDecreasingRearr h y := fun x ↦ by
    have hper_y : Function.Periodic (fun y ↦ periodicSymmDecreasingRearr f (x + z) *
        g (x + z - y) * periodicSymmDecreasingRearr h y) (2 * π) := fun y ↦ by
      have hg_sub : g (x + z - (y + 2 * π)) = g (x + z - y) := by
        rw [show x + z - (y + 2 * π) = (x + z - y) - 2 * π by ring]
        exact (hg_per (x + z - y - 2 * π)).symm.trans (by ring_nf)
      change periodicSymmDecreasingRearr f (x + z) * g (x + z - (y + 2 * π)) *
          periodicSymmDecreasingRearr h (y + 2 * π) = _
      rw [hg_sub, hH_per y]
    have hsub := lintegral_Ioo_add_of_periodic hper_y z
    simpa only [show ∀ y : ℝ, x + z - (y + z) = x - y from fun y ↦ by ring] using hsub
  have hper_x : Function.Periodic (fun x ↦ ∫⁻ y in Ioo (-π) π,
      periodicSymmDecreasingRearr f x * g (x - y) * periodicSymmDecreasingRearr h y) (2 * π) :=
    fun x ↦ lintegral_congr fun y ↦ by
      have hg_add : g (x + 2 * π - y) = g (x - y) := by
        rw [show x + 2 * π - y = (x - y) + 2 * π by ring]; exact hg_per (x - y)
      change periodicSymmDecreasingRearr f (x + 2 * π) * g (x + 2 * π - y) *
          periodicSymmDecreasingRearr h y = _
      rw [hF_per x, hg_add]
  rw [h1]; simp_rw [hy_eq]; exact lintegral_Ioo_add_of_periodic hper_x z

end Sufficiency

/-! ### Continuity of `circleRieszSet` and Level-by-Level Equality -/

section LevelEquality

private lemma strictAntiOn_pos_lt_top {g : ℝ → ℝ≥0∞} (hg : StrictAntiOn g (Ioo 0 π))
    {t : ℝ} (ht : t ∈ Ioo 0 π) : 0 < g t ∧ g t < ∞ := by
  refine ⟨?_, ?_⟩
  · have ht2 : (t + π) / 2 ∈ Ioo 0 π := ⟨by linarith [ht.1, ht.2], by linarith [ht.2]⟩
    exact lt_of_le_of_lt zero_le (hg ht ht2 (by linarith [ht.2]))
  · have ht1 : t / 2 ∈ Ioo 0 π := ⟨by linarith [ht.1], by linarith [ht.1, ht.2]⟩
    exact lt_of_lt_of_le (hg ht1 ht (by linarith [ht.1])) le_top

private lemma circleLevelRadius_mem_Icc_of_between {g : ℝ → ℝ≥0∞}
    (hg : StrictAntiOn g (Ioo 0 π)) {r₁ r₂ s : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) (hr₂ : r₂ < π)
    (hs1 : g r₂ < ENNReal.ofReal s) (hs2 : ENNReal.ofReal s < g r₁) :
    circleLevelRadius g s ∈ Icc r₁ r₂ := by
  let S := Ioo 0 π ∩ {t | ENNReal.ofReal s < g t}
  have hr₁_mem : r₁ ∈ S := ⟨⟨hr₁, hr₁₂.trans hr₂⟩, hs2⟩
  refine ⟨le_csSup ⟨π, fun _ h ↦ h.1.2.le⟩ hr₁_mem, csSup_le ⟨r₁, hr₁_mem⟩ fun t ht ↦ ?_⟩
  by_contra hlt; push Not at hlt
  have hle : g t ≤ g r₂ := hg.antitoneOn ⟨hr₁.trans hr₁₂, hr₂⟩ ht.1 hlt.le
  exact (hs1.trans ht.2).not_ge hle

private lemma circleRieszSet_rearr_superlevel_le {f g h : ℝ → ℝ≥0∞}
    (hf : Measurable f) (hh : Measurable h) (u s t : ℝ) :
    circleRieszSet (circleLevelRadius g s) {x | ENNReal.ofReal u < f x}
      {y | ENNReal.ofReal t < h y} ≤
    circleRieszSet (circleLevelRadius g s)
      {x | ENNReal.ofReal u < periodicSymmDecreasingRearr f x}
      {y | ENNReal.ofReal t < periodicSymmDecreasingRearr h y} := by
  have hV_top : volume (Ioo (-π) π) ≠ ∞ := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top
  have hEq_of : ∀ (q : ℝ → ℝ≥0∞) (v : ℝ),
      {x | ENNReal.ofReal v < periodicSymmDecreasingRearr q x} ∩ Ioo (-π) π =ᵐ[volume]
        Ioo (-(volume ({y | ENNReal.ofReal v < q y} ∩ Ioo (-π) π)).toReal / 2)
          ((volume ({y | ENNReal.ofReal v < q y} ∩ Ioo (-π) π)).toReal / 2) ∩ Ioo (-π) π :=
    fun q v ↦ EventuallyEqSet.of_eq <| by
      let S := {y | ENNReal.ofReal v < q y} ∩ Ioo (-π) π
      have hfin : volume S ≠ ∞ := ne_top_of_le_ne_top hV_top (measure_mono inter_subset_right)
      have hle2π : (volume S).toReal ≤ 2 * π := by
        have hm := ENNReal.toReal_mono hV_top (measure_mono (inter_subset_right : S ⊆ Ioo (-π) π))
        rw [Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith [Real.pi_pos])] at hm; linarith
      rw [inter_eq_left.2 (Ioo_subset_Ioo (by linarith) (by linarith))]
      ext x; simp only [mem_inter_iff, mem_ofPred_eq, mem_Ioo]
      refine ⟨fun ⟨hx1, hx2⟩ ↦ ?_, fun hx ↦ ?_⟩
      · have hlt := (lt_periodicSymmDecreasingRearr_iff_of_mem_Ioo hx2).1 hx1
        have hpos : 0 < (volume S).toReal := ENNReal.toReal_pos (pos_of_gt hlt).ne' hfin
        rw [← ENNReal.ofReal_toReal hfin, ENNReal.ofReal_lt_ofReal_iff hpos] at hlt
        simpa only [neg_div] using abs_lt.1 (by linarith : |x| < (volume S).toReal / 2)
      · have hxI : x ∈ Ioo (-π) π := ⟨by linarith [hx.1], by linarith [hx.2]⟩
        refine ⟨(lt_periodicSymmDecreasingRearr_iff_of_mem_Ioo hxI).2 ?_, hxI⟩
        rw [← ENNReal.ofReal_toReal hfin, ENNReal.ofReal_lt_ofReal_iff (by linarith [hx.1, hx.2])]
        have habs : |x| < (volume S).toReal / 2 := abs_lt.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩
        linarith
  rw [circleRieszSet_congr_ae (hEq_of f u) (hEq_of h t)]
  exact circleRieszSet_le_rearr (circleLevelRadius g s)
    (measurableSet_lt measurable_const hf) (measurableSet_lt measurable_const hh)

private lemma lintegral_superlevel_eq_circleRieszSet {g : ℝ → ℝ≥0∞}
    (hg_per : Function.Periodic g (2 * π)) (hg_even : ∀ x, g (-x) = g x)
    (hg_anti : AntitoneOn g (Ioo 0 π)) (q₁ q₂ : ℝ → ℝ≥0∞) (u s t : ℝ) :
    (∫⁻ x in Ioo (-π) π, ∫⁻ y in Ioo (-π) π,
      {x | ENNReal.ofReal u < q₁ x}.indicator (1 : ℝ → ℝ≥0∞) x *
      {z | ENNReal.ofReal s < g z}.indicator 1 (x - y) *
      {y | ENNReal.ofReal t < q₂ y}.indicator 1 y) =
    circleRieszSet (circleLevelRadius g s) {x | ENNReal.ofReal u < q₁ x}
      {y | ENNReal.ofReal t < q₂ y} := by
  have hind : {z | ENNReal.ofReal s < g z}.indicator (1 : ℝ → ℝ≥0∞) =ᵐ[volume]
      (circleArc (circleLevelRadius g s)).indicator 1 :=
    (eventuallyEqSet_iff.mp (superlevel_ae_eq_circleArc hg_per hg_even hg_anti s)).mono
      fun z hz ↦ by
        by_cases hzm : z ∈ circleArc (circleLevelRadius g s)
        · rw [Set.indicator_of_mem (hz.2 hzm), Set.indicator_of_mem hzm]
        · rw [Set.indicator_of_notMem (mt hz.1 hzm), Set.indicator_of_notMem hzm]
  exact setLIntegral_congr_fun measurableSet_Ioo fun x _ ↦ lintegral_congr_ae <| by
    filter_upwards [ae_restrict_of_ae ((Measure.measurePreserving_sub_left (volume : Measure ℝ)
      x).quasiMeasurePreserving.ae_eq_comp hind)] with y hy
    dsimp only [Function.comp_def] at hy; rw [hy]

private lemma measurable_circleRieszSet_superlevel {g q₁ q₂ : ℝ → ℝ≥0∞}
    (hg : Measurable g) (hq₁ : Measurable q₁) (hq₂ : Measurable q₂)
    (hg_per : Function.Periodic g (2 * π)) (hg_even : ∀ x, g (-x) = g x)
    (hg_anti : AntitoneOn g (Ioo 0 π)) :
    Measurable fun p : ℝ × ℝ × ℝ ↦ circleRieszSet (circleLevelRadius g p.2.1)
      {x | ENNReal.ofReal p.1 < q₁ x} {y | ENNReal.ofReal p.2.2 < q₂ y} := by
  let μC : Measure ℝ := volume.restrict (Ioo (-π) π)
  have hm_ic : ∀ {α : Type} [MeasurableSpace α] {a : α → ℝ} {b : α → ℝ≥0∞},
      Measurable a → Measurable b →
      Measurable fun z ↦ ({v : ℝ | ENNReal.ofReal v < b z}).indicator (1 : ℝ → ℝ≥0∞) (a z) :=
    fun {α _ a b} ha hb ↦ by
      rw [show (fun z ↦ ({v : ℝ | ENNReal.ofReal v < b z}).indicator (1 : ℝ → ℝ≥0∞) (a z)) =
        {z | ENNReal.ofReal (a z) < b z}.indicator 1 from funext fun z ↦ by
          simp only [Set.indicator, Pi.one_apply, mem_ofPred_eq]]
      exact measurable_const.indicator (measurableSet_lt (ENNReal.measurable_ofReal.comp ha) hb)
  let F : (ℝ × ℝ) × (ℝ × ℝ × ℝ) → ℝ≥0∞ := fun q ↦
    ({v : ℝ | ENNReal.ofReal v < q₁ q.1.1}).indicator 1 q.2.1 *
    ({v : ℝ | ENNReal.ofReal v < g (q.1.1 - q.1.2)}).indicator 1 q.2.2.1 *
    ({v : ℝ | ENNReal.ofReal v < q₂ q.1.2}).indicator 1 q.2.2.2
  have hFm : Measurable F := ((hm_ic (measurable_fst.comp measurable_snd)
      (hq₁.comp (measurable_fst.comp measurable_fst))).mul (hm_ic (measurable_fst.comp
        (measurable_snd.comp measurable_snd)) (hg.comp ((measurable_fst.comp
          measurable_fst).sub (measurable_snd.comp measurable_fst))))).mul
      (hm_ic (measurable_snd.comp (measurable_snd.comp measurable_snd))
        (hq₂.comp (measurable_snd.comp measurable_fst)))
  have hInt : Measurable fun p : ℝ × ℝ × ℝ ↦ ∫⁻ xy : ℝ × ℝ, F (xy, p) ∂(μC.prod μC) :=
    Measurable.lintegral_prod_right' (hFm.comp measurable_swap)
  rw [show (fun p : ℝ × ℝ × ℝ ↦ circleRieszSet (circleLevelRadius g p.2.1)
      {x | ENNReal.ofReal p.1 < q₁ x} {y | ENNReal.ofReal p.2.2 < q₂ y}) =
      (fun p : ℝ × ℝ × ℝ ↦ ∫⁻ xy : ℝ × ℝ, F (xy, p) ∂(μC.prod μC)) from
    funext fun p ↦ by
      symm
      rw [lintegral_prod (fun xy : ℝ × ℝ ↦ F (xy, p))
        (hFm.comp (measurable_id.prodMk measurable_const)).aemeasurable]
      exact lintegral_superlevel_eq_circleRieszSet hg_per hg_even hg_anti q₁ q₂ p.1 p.2.1 p.2.2]
  exact hInt

private lemma lintegral_circle_layerCake_split {g q₁ q₂ : ℝ → ℝ≥0∞}
    (hg : Measurable g) (hq₁ : Measurable q₁) (hq₂ : Measurable q₂)
    (hg_per : Function.Periodic g (2 * π)) (hg_even : ∀ x, g (-x) = g x)
    (hg_anti : AntitoneOn g (Ioo 0 π)) :
    (∫⁻ p : ℝ × ℝ × ℝ, circleRieszSet (circleLevelRadius g p.2.1)
      {x | ENNReal.ofReal p.1 < q₁ x} {y | ENNReal.ofReal p.2.2 < q₂ y}
      ∂((volume.restrict (Ioi (0 : ℝ))).prod
        ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))))) =
    ∫⁻ x in Ioo (-π) π, ∫⁻ y in Ioo (-π) π, q₁ x * g (x - y) * q₂ y := by
  rw [lintegral_circle_triple_eq_layerCake hq₁ hg hq₂]
  have hm := measurable_circleRieszSet_superlevel hg hq₁ hq₂ hg_per hg_even hg_anti
  rw [lintegral_prod _ hm.aemeasurable]
  refine lintegral_congr fun u ↦ ?_
  have hm2 : Measurable fun y : ℝ × ℝ ↦ circleRieszSet (circleLevelRadius g y.1)
      {x | ENNReal.ofReal u < q₁ x} {y_1 | ENNReal.ofReal y.2 < q₂ y_1} :=
    hm.comp (measurable_const.prodMk measurable_id)
  rw [lintegral_prod _ hm2.aemeasurable]
  refine lintegral_congr fun s ↦ lintegral_congr fun t ↦
    (lintegral_superlevel_eq_circleRieszSet hg_per hg_even hg_anti q₁ q₂ u s t).symm

private lemma circleRieszSet_eq_of_ae_level_eq {g : ℝ → ℝ≥0∞}
    (hg_strictAnti : StrictAntiOn g (Ioo 0 π)) {A B A' B' : Set ℝ}
    (h_ae_s : ∀ᵐ s ∂(volume.restrict (Ioi (0 : ℝ))),
      circleRieszSet (circleLevelRadius g s) A B =
        circleRieszSet (circleLevelRadius g s) A' B') :
    ∀ r ∈ Ioo 0 π, circleRieszSet r A B = circleRieszSet r A' B' := by
  intro r hr
  let μI : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  have hseq : ∀ n : ℕ, ∃ s : ℝ, s ∈ Ioi 0 ∧
      circleLevelRadius g s ∈ Icc (max (r / 2) (r - 1 / (n + 1 : ℝ)))
        (min ((r + π) / 2) (r + 1 / (n + 1 : ℝ))) ∧
      circleRieszSet (circleLevelRadius g s) A B =
        circleRieszSet (circleLevelRadius g s) A' B' := fun n ↦ by
    let r₁ := max (r / 2) (r - 1 / (n + 1 : ℝ))
    let r₂ := min ((r + π) / 2) (r + 1 / (n + 1 : ℝ))
    have hinv : (0 : ℝ) < 1 / (n + 1 : ℝ) := by positivity
    have hr₁ : 0 < r₁ := lt_max_of_lt_left (by linarith [hr.1])
    have hr₁_lt : r₁ < r := max_lt (by linarith [hr.1]) (by linarith [hinv])
    have hlt_r₂ : r < r₂ := lt_min (by linarith [hr.2]) (by linarith [hinv])
    have hr₁₂ : r₁ < r₂ := hr₁_lt.trans hlt_r₂
    have hr₂ : r₂ < π := min_lt_of_left_lt (by linarith [hr.2])
    have hg₁ := strictAntiOn_pos_lt_top hg_strictAnti ⟨hr₁, hr₁₂.trans hr₂⟩
    have hg₂ := strictAntiOn_pos_lt_top hg_strictAnti ⟨hr₁.trans hr₁₂, hr₂⟩
    have hlt_g : g r₂ < g r₁ := hg_strictAnti ⟨hr₁, hr₁₂.trans hr₂⟩ ⟨hr₁.trans hr₁₂, hr₂⟩ hr₁₂
    have hlt_R : (g r₂).toReal < (g r₁).toReal :=
      (ENNReal.toReal_lt_toReal hg₂.2.ne hg₁.2.ne).2 hlt_g
    have hpos_vol : 0 < μI (Ioo (g r₂).toReal (g r₁).toReal) := by
      have hsub : Ioo (g r₂).toReal (g r₁).toReal ⊆ Ioi 0 := fun _ hx ↦
        ENNReal.toReal_nonneg.trans_lt hx.1
      rw [Measure.restrict_apply measurableSet_Ioo, inter_eq_left.2 hsub, Real.volume_Ioo]
      exact ENNReal.ofReal_pos.2 (sub_pos.2 hlt_R)
    have hnonempty : (Ioo (g r₂).toReal (g r₁).toReal ∩ {s |
        circleRieszSet (circleLevelRadius g s) A B =
          circleRieszSet (circleLevelRadius g s) A' B'}).Nonempty := by
      by_contra hE; rw [Set.not_nonempty_iff_eq_empty] at hE
      have h0 : μI (Ioo (g r₂).toReal (g r₁).toReal) = 0 := by
        refine measure_mono_null (fun s hs ↦ ?_) h_ae_s
        intro heq_s; exact Set.eq_empty_iff_forall_notMem.1 hE s ⟨hs, heq_s⟩
      exact hpos_vol.ne' h0
    obtain ⟨s, hsI, hs_eq⟩ := hnonempty
    have hs_pos : 0 < s := ENNReal.toReal_nonneg.trans_lt hsI.1
    have hof_1 : g r₂ < ENNReal.ofReal s := by
      rw [← ENNReal.ofReal_toReal hg₂.2.ne]
      exact ENNReal.ofReal_lt_ofReal_iff hs_pos |>.2 hsI.1
    have hof_2 : ENNReal.ofReal s < g r₁ := by
      rw [← ENNReal.ofReal_toReal hg₁.2.ne]
      exact ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_pos hg₁.1.ne' hg₁.2.ne) |>.2 hsI.2
    exact ⟨s, hs_pos, circleLevelRadius_mem_Icc_of_between hg_strictAnti hr₁ hr₁₂ hr₂ hof_1 hof_2,
      hs_eq⟩
  choose s _ hs_mem hs_eq using hseq
  let rn := fun n ↦ circleLevelRadius g (s n)
  have hrn_tend : Tendsto rn atTop (𝓝 r) := by
    have hlo : Tendsto (fun n : ℕ ↦ max (r / 2) (r - 1 / (n + 1 : ℝ))) atTop (𝓝 r) := by
      have h1 : Tendsto (fun n : ℕ ↦ r - 1 / (n + 1 : ℝ)) atTop (𝓝 r) := by
        simpa using (tendsto_const_nhds (x := r)).sub tendsto_one_div_add_atTop_nhds_zero_nat
      have hm := (tendsto_const_nhds (x := r / 2)).max h1
      rwa [max_eq_right (by linarith [hr.1] : r / 2 ≤ r)] at hm
    have hhi : Tendsto (fun n : ℕ ↦ min ((r + π) / 2) (r + 1 / (n + 1 : ℝ))) atTop (𝓝 r) := by
      have h2 : Tendsto (fun n : ℕ ↦ r + 1 / (n + 1 : ℝ)) atTop (𝓝 r) := by
        simpa using (tendsto_const_nhds (x := r)).add tendsto_one_div_add_atTop_nhds_zero_nat
      have hm := (tendsto_const_nhds (x := (r + π) / 2)).min h2
      rwa [min_eq_right (by linarith [hr.2] : r ≤ (r + π) / 2)] at hm
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlo hhi
      (fun n ↦ (hs_mem n).1) (fun n ↦ (hs_mem n).2)
  have hcontL : Tendsto (fun n ↦ (circleRieszSet (rn n) A B).toReal) atTop
      (𝓝 (circleRieszSet r A B).toReal) :=
    ((continuousOn_circleRieszSet A B).continuousWithinAt ⟨hr.1.le, hr.2.le⟩).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hrn_tend
        (.of_forall fun n ↦ circleLevelRadius_mem_Icc g (s n)))
  have hcontR : Tendsto (fun n ↦ (circleRieszSet (rn n) A' B').toReal) atTop
      (𝓝 (circleRieszSet r A' B').toReal) :=
    ((continuousOn_circleRieszSet A' B').continuousWithinAt ⟨hr.1.le, hr.2.le⟩).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hrn_tend
        (.of_forall fun n ↦ circleLevelRadius_mem_Icc g (s n)))
  have htoReal : (circleRieszSet r A B).toReal = (circleRieszSet r A' B').toReal :=
    tendsto_nhds_unique (hcontL.congr fun n ↦ congrArg ENNReal.toReal (hs_eq n)) hcontR
  exact (ENNReal.toReal_eq_toReal_iff' (circleRieszSet_ne_top r A B)
    (circleRieszSet_ne_top r A' B')).1 htoReal

private lemma circleRieszSet_iSup_superlevel {q₁ q₂ : ℝ → ℝ≥0∞}
    (hq₁ : Measurable q₁) (hq₂ : Measurable q₂) {r u t : ℝ} (hu : 0 < u) (ht : 0 < t)
    {seq₁ seq₂ : ℕ → ℝ} (hanti1 : StrictAnti seq₁) (hanti2 : StrictAnti seq₂)
    (hb1 : ∀ n, u < seq₁ n ∧ seq₁ n < u + 1 / (n + 1 : ℝ))
    (hb2 : ∀ n, t < seq₂ n ∧ seq₂ n < t + 1 / (n + 1 : ℝ)) :
    (⨆ n : ℕ, circleRieszSet r {x | ENNReal.ofReal (seq₁ n) < q₁ x}
      {y | ENNReal.ofReal (seq₂ n) < q₂ y}) =
    circleRieszSet r {x | ENNReal.ofReal u < q₁ x} {y | ENNReal.ofReal t < q₂ y} := by
  let S₁ (n : ℕ) : Set ℝ := {x | ENNReal.ofReal (seq₁ n) < q₁ x}
  let S₂ (n : ℕ) : Set ℝ := {y | ENNReal.ofReal (seq₂ n) < q₂ y}
  have hS₁_mono : Monotone S₁ := fun m n hmn x hx ↦
    (ENNReal.ofReal_le_ofReal (hanti1.antitone hmn)).trans_lt hx
  have hS₂_mono : Monotone S₂ := fun m n hmn y hy ↦
    (ENNReal.ofReal_le_ofReal (hanti2.antitone hmn)).trans_lt hy
  have hS₁_union : ⋃ n, S₁ n = {x | ENNReal.ofReal u < q₁ x} := by
    ext x; simp only [mem_iUnion, mem_ofPred_eq, S₁]; constructor
    · rintro ⟨n, hn⟩; exact (ENNReal.ofReal_le_ofReal (hb1 n).1.le).trans_lt hn
    · intro hx
      rcases eq_or_ne (q₁ x) ∞ with htop | hfin
      · exact ⟨0, htop ▸ ENNReal.ofReal_lt_top⟩
      · have hxR : u < (q₁ x).toReal := (ENNReal.ofReal_lt_iff_lt_toReal hu.le hfin).1 hx
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hxR)
        refine ⟨n, ?_⟩
        rw [← ENNReal.ofReal_toReal hfin]
        exact ENNReal.ofReal_lt_ofReal_iff (hu.trans hxR) |>.2 ((hb1 n).2.trans (by linarith))
  have hS₂_union : ⋃ n, S₂ n = {y | ENNReal.ofReal t < q₂ y} := by
    ext y; simp only [mem_iUnion, mem_ofPred_eq, S₂]; constructor
    · rintro ⟨n, hn⟩; exact (ENNReal.ofReal_le_ofReal (hb2 n).1.le).trans_lt hn
    · intro hy
      rcases eq_or_ne (q₂ y) ∞ with htop | hfin
      · exact ⟨0, htop ▸ ENNReal.ofReal_lt_top⟩
      · have hyR : t < (q₂ y).toReal := (ENNReal.ofReal_lt_iff_lt_toReal ht.le hfin).1 hy
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hyR)
        refine ⟨n, ?_⟩
        rw [← ENNReal.ofReal_toReal hfin]
        exact ENNReal.ofReal_lt_ofReal_iff (ht.trans hyR) |>.2 ((hb2 n).2.trans (by linarith))
  have hind1_sup : ∀ x, (⨆ n, (S₁ n).indicator (1 : ℝ → ℝ≥0∞) x) =
      {x | ENNReal.ofReal u < q₁ x}.indicator 1 x := fun x ↦ by
    rw [← hS₁_union]
    by_cases hx : x ∈ ⋃ n, S₁ n
    · obtain ⟨n, hn⟩ := mem_iUnion.1 hx
      rw [Set.indicator_of_mem hx]
      exact le_antisymm (iSup_le fun _ ↦ Set.indicator_le_self _ _ _)
        (le_iSup_of_le n (by simp [hn]))
    · rw [Set.indicator_of_notMem hx]
      simp only [mem_iUnion, not_exists] at hx; simp [hx]
  have hind2_sup : ∀ y, (⨆ n, (S₂ n).indicator (1 : ℝ → ℝ≥0∞) y) =
      {y | ENNReal.ofReal t < q₂ y}.indicator 1 y := fun y ↦ by
    rw [← hS₂_union]
    by_cases hy : y ∈ ⋃ n, S₂ n
    · obtain ⟨n, hn⟩ := mem_iUnion.1 hy
      rw [Set.indicator_of_mem hy]
      exact le_antisymm (iSup_le fun _ ↦ Set.indicator_le_self _ _ _)
        (le_iSup_of_le n (by simp [hn]))
    · rw [Set.indicator_of_notMem hy]
      simp only [mem_iUnion, not_exists] at hy; simp [hy]
  have hinner_sup : ∀ x, (⨆ n, ∫⁻ y in Ioo (-π) π,
      (S₁ n).indicator (1 : ℝ → ℝ≥0∞) x * (circleArc r).indicator 1 (x - y) *
        (S₂ n).indicator 1 y) =
      ∫⁻ y in Ioo (-π) π, {x | ENNReal.ofReal u < q₁ x}.indicator (1 : ℝ → ℝ≥0∞) x *
        (circleArc r).indicator 1 (x - y) * {y | ENNReal.ofReal t < q₂ y}.indicator 1 y :=
    fun x ↦ by
      have hm_fn : ∀ n, Measurable (fun y ↦ (S₁ n).indicator (1 : ℝ → ℝ≥0∞) x *
          (circleArc r).indicator 1 (x - y) * (S₂ n).indicator 1 y) := fun n ↦
        (measurable_const.mul ((measurable_const.indicator (measurableSet_circleArc r)).comp
          (measurable_const.sub measurable_id))).mul
          (measurable_const.indicator (measurableSet_lt measurable_const hq₂))
      have hmono_fn : Monotone fun n y ↦ (S₁ n).indicator (1 : ℝ → ℝ≥0∞) x *
          (circleArc r).indicator 1 (x - y) * (S₂ n).indicator 1 y := fun m n hmn y ↦
        mul_le_mul' (mul_le_mul' (Set.indicator_le_indicator_of_subset (hS₁_mono hmn)
          (fun _ ↦ bot_le) x) le_rfl)
          (Set.indicator_le_indicator_of_subset (hS₂_mono hmn) (fun _ ↦ bot_le) y)
      rw [← lintegral_iSup hm_fn hmono_fn]
      refine lintegral_congr fun y ↦ ?_
      have hpt : (⨆ n, (S₁ n).indicator (1 : ℝ → ℝ≥0∞) x * (circleArc r).indicator 1 (x - y) *
          (S₂ n).indicator 1 y) =
          (⨆ n, (S₁ n).indicator (1 : ℝ → ℝ≥0∞) x) * (circleArc r).indicator 1 (x - y) *
            (⨆ n, (S₂ n).indicator 1 y) := by
        refine le_antisymm (iSup_le fun n ↦ mul_le_mul' (mul_le_mul'
          (le_iSup (fun k ↦ (S₁ k).indicator (1 : ℝ → ℝ≥0∞) x) n) le_rfl)
          (le_iSup (fun k ↦ (S₂ k).indicator (1 : ℝ → ℝ≥0∞) y) n)) ?_
        by_cases h1 : ∃ n, x ∈ S₁ n
        · by_cases h2 : ∃ n, y ∈ S₂ n
          · obtain ⟨n₁, hn₁⟩ := h1; obtain ⟨n₂, hn₂⟩ := h2
            let N := max n₁ n₂
            have hN1 : x ∈ S₁ N := hS₁_mono (le_max_left _ _) hn₁
            have hN2 : y ∈ S₂ N := hS₂_mono (le_max_right _ _) hn₂
            have hs1 : (⨆ n, (S₁ n).indicator (1 : ℝ → ℝ≥0∞) x) = 1 := by
              rw [hind1_sup, Set.indicator_of_mem (hS₁_union ▸ mem_iUnion.2 ⟨N, hN1⟩)]; rfl
            have hs2 : (⨆ n, (S₂ n).indicator (1 : ℝ → ℝ≥0∞) y) = 1 := by
              rw [hind2_sup, Set.indicator_of_mem (hS₂_union ▸ mem_iUnion.2 ⟨N, hN2⟩)]; rfl
            refine le_trans ?_ (le_iSup (fun n ↦ (S₁ n).indicator (1 : ℝ → ℝ≥0∞) x *
              (circleArc r).indicator 1 (x - y) * (S₂ n).indicator 1 y) N)
            rw [hs1, hs2, Set.indicator_of_mem hN1, Set.indicator_of_mem hN2]; rfl
          · push Not at h2
            have h0 : (⨆ n, (S₂ n).indicator (1 : ℝ → ℝ≥0∞) y) = 0 := by simp [h2]
            rw [h0, mul_zero]; exact bot_le
        · push Not at h1
          have h0 : (⨆ n, (S₁ n).indicator (1 : ℝ → ℝ≥0∞) x) = 0 := by simp [h1]
          rw [h0, zero_mul, zero_mul]; exact bot_le
      rw [hpt, hind1_sup, hind2_sup]
  have hm_outer : ∀ n, Measurable fun x ↦ ∫⁻ y in Ioo (-π) π,
      (S₁ n).indicator (1 : ℝ → ℝ≥0∞) x * (circleArc r).indicator 1 (x - y) *
        (S₂ n).indicator 1 y := fun n ↦ by
    have hm2 : Measurable fun p : ℝ × ℝ ↦ (S₁ n).indicator (1 : ℝ → ℝ≥0∞) p.1 *
        (circleArc r).indicator 1 (p.1 - p.2) * (S₂ n).indicator 1 p.2 :=
      ((measurable_const.indicator (measurableSet_lt measurable_const hq₁)).comp
        measurable_fst |>.mul ((measurable_const.indicator (measurableSet_circleArc r)).comp
        (measurable_fst.sub measurable_snd))).mul
        ((measurable_const.indicator (measurableSet_lt measurable_const hq₂)).comp
          measurable_snd)
    exact Measurable.lintegral_prod_right' hm2
  have hmono_outer : Monotone fun n x ↦ ∫⁻ y in Ioo (-π) π,
      (S₁ n).indicator (1 : ℝ → ℝ≥0∞) x * (circleArc r).indicator 1 (x - y) *
        (S₂ n).indicator 1 y := fun m n hmn x ↦
    setLIntegral_mono' measurableSet_Ioo fun y _ ↦ mul_le_mul' (mul_le_mul'
      (Set.indicator_le_indicator_of_subset (hS₁_mono hmn) (fun _ ↦ bot_le) x) le_rfl)
      (Set.indicator_le_indicator_of_subset (hS₂_mono hmn) (fun _ ↦ bot_le) y)
  simp only [circleRieszSet_def]
  rw [← lintegral_iSup hm_outer hmono_outer]
  exact lintegral_congr hinner_sup

private lemma exists_decreasing_seq_in_full_prod {G : ℝ × ℝ → Prop}
    (hG_ae : ∀ᵐ ut : ℝ × ℝ ∂((volume.restrict (Ioi (0 : ℝ))).prod
      (volume.restrict (Ioi (0 : ℝ)))), G ut)
    {u t : ℝ} (hu : 0 < u) (ht : 0 < t) :
    ∃ seq : ℕ → ℝ × ℝ, (∀ n, G (seq n)) ∧
      StrictAnti (fun n ↦ (seq n).1) ∧ StrictAnti (fun n ↦ (seq n).2) ∧
      (∀ n, u < (seq n).1 ∧ (seq n).1 < u + 1 / (n + 1 : ℝ)) ∧
      (∀ n, t < (seq n).2 ∧ (seq n).2 < t + 1 / (n + 1 : ℝ)) := by
  let μI : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  have hG_box : ∀ a₁ b₁ a₂ b₂ : ℝ, 0 ≤ a₁ → a₁ < b₁ → 0 ≤ a₂ → a₂ < b₂ →
      ∃ p, G p ∧ p ∈ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂ := fun a₁ b₁ a₂ b₂ ha₁ hb₁ ha₂ hb₂ ↦ by
    have hpos : 0 < (μI.prod μI) (Ioo a₁ b₁ ×ˢ Ioo a₂ b₂) := by
      rw [Measure.prod_prod, Measure.restrict_apply measurableSet_Ioo,
        Measure.restrict_apply measurableSet_Ioo,
        inter_eq_left.2 (show Ioo a₁ b₁ ⊆ Ioi 0 from fun _ hx ↦ ha₁.trans_lt hx.1),
        inter_eq_left.2 (show Ioo a₂ b₂ ⊆ Ioi 0 from fun _ hx ↦ ha₂.trans_lt hx.1),
        Real.volume_Ioo, Real.volume_Ioo]
      exact ENNReal.mul_pos (ENNReal.ofReal_pos.2 (sub_pos.2 hb₁)).ne'
        (ENNReal.ofReal_pos.2 (sub_pos.2 hb₂)).ne'
    by_contra hE; push Not at hE
    have hnull : (μI.prod μI) (Ioo a₁ b₁ ×ˢ Ioo a₂ b₂) = 0 :=
      measure_mono_null (s := Ioo a₁ b₁ ×ˢ Ioo a₂ b₂) (t := {p | ¬G p})
        (fun p hp hg ↦ hE p hg hp) hG_ae
    exact hpos.ne' hnull
  let P (n : ℕ) (p : ℝ × ℝ) : Prop :=
    G p ∧ u < p.1 ∧ p.1 < u + 1 / (n + 1 : ℝ) ∧ t < p.2 ∧ p.2 < t + 1 / (n + 1 : ℝ)
  have h0 : ∃ p, P 0 p := by
    obtain ⟨p, hpG, hpI⟩ := hG_box u (u + 1) t (t + 1) hu.le (by linarith) ht.le (by linarith)
    exact ⟨p, hpG, hpI.1.1, by simpa using hpI.1.2, hpI.2.1, by simpa using hpI.2.2⟩
  have hsucc : ∀ (n : ℕ) (p : ℝ × ℝ), P n p →
      ∃ q, P (n + 1) q ∧ q.1 < p.1 ∧ q.2 < p.2 := fun n p hp ↦ by
    have hinv : (0 : ℝ) < 1 / ((n + 1 : ℕ) + 1 : ℝ) := by positivity
    let b₁ := min p.1 (u + 1 / ((n + 1 : ℕ) + 1 : ℝ))
    let b₂ := min p.2 (t + 1 / ((n + 1 : ℕ) + 1 : ℝ))
    have hb₁ : u < b₁ := lt_min hp.2.1 (by linarith)
    have hb₂ : t < b₂ := lt_min hp.2.2.2.1 (by linarith)
    obtain ⟨q, hqG, hqI⟩ := hG_box u b₁ t b₂ hu.le hb₁ ht.le hb₂
    refine ⟨q, ⟨hqG, hqI.1.1, (hqI.1.2.trans_le (min_le_right _ _)).trans_eq (by push_cast; rfl),
      hqI.2.1, (hqI.2.2.trans_le (min_le_right _ _)).trans_eq (by push_cast; rfl)⟩,
      hqI.1.2.trans_le (min_le_left _ _), hqI.2.2.trans_le (min_le_left _ _)⟩
  choose f0 hf0 using h0
  choose fsucc hfsucc using hsucc
  let S : (n : ℕ) → {p : ℝ × ℝ // P n p} :=
    Nat.rec ⟨f0, hf0⟩ fun n ih ↦ ⟨fsucc n ih.1 ih.2, (hfsucc n ih.1 ih.2).1⟩
  refine ⟨fun n ↦ (S n).1, fun n ↦ (S n).2.1,
    strictAnti_nat_of_succ_lt fun n ↦ (hfsucc n (S n).1 (S n).2).2.1,
    strictAnti_nat_of_succ_lt fun n ↦ (hfsucc n (S n).1 (S n).2).2.2,
    fun n ↦ ⟨(S n).2.2.1, (S n).2.2.2.1⟩, fun n ↦ ⟨(S n).2.2.2.2.1, (S n).2.2.2.2.2⟩⟩

private lemma ae_level_eq_of_lintegral_eq {L R : ℝ → ℝ → ℝ → ℝ≥0∞}
    (hL_le_R : ∀ u s t, L u s t ≤ R u s t)
    (hLm : Measurable fun p : ℝ × ℝ × ℝ ↦ L p.1 p.2.1 p.2.2)
    (hRm : Measurable fun p : ℝ × ℝ × ℝ ↦ R p.1 p.2.1 p.2.2)
    (hInt_eq : (∫⁻ p : ℝ × ℝ × ℝ, L p.1 p.2.1 p.2.2
        ∂((volume.restrict (Ioi (0 : ℝ))).prod
          ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))))) =
      ∫⁻ p : ℝ × ℝ × ℝ, R p.1 p.2.1 p.2.2
        ∂((volume.restrict (Ioi (0 : ℝ))).prod
          ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ))))))
    (hInt_R_lt_top : (∫⁻ p : ℝ × ℝ × ℝ, R p.1 p.2.1 p.2.2
        ∂((volume.restrict (Ioi (0 : ℝ))).prod
          ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))))) < ∞) :
    ∀ᵐ ut : ℝ × ℝ ∂((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))),
      ∀ᵐ s ∂(volume.restrict (Ioi (0 : ℝ))), L ut.1 s ut.2 = R ut.1 s ut.2 := by
  let μI : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  have hdiff_zero : (∫⁻ p : ℝ × ℝ × ℝ, R p.1 p.2.1 p.2.2 - L p.1 p.2.1 p.2.2
      ∂(μI.prod (μI.prod μI))) = 0 := by
    have hadd : (∫⁻ p : ℝ × ℝ × ℝ, L p.1 p.2.1 p.2.2 ∂(μI.prod (μI.prod μI))) +
        (∫⁻ p : ℝ × ℝ × ℝ, R p.1 p.2.1 p.2.2 - L p.1 p.2.1 p.2.2 ∂(μI.prod (μI.prod μI))) =
        ∫⁻ p : ℝ × ℝ × ℝ, R p.1 p.2.1 p.2.2 ∂(μI.prod (μI.prod μI)) := by
      rw [← lintegral_add_left hLm]
      exact lintegral_congr fun ⟨u, s, t⟩ ↦ add_tsub_cancel_of_le (hL_le_R u s t)
    rw [hInt_eq] at hadd
    by_contra hne
    exact (ENNReal.lt_add_right hInt_R_lt_top.ne hne).ne hadd.symm
  have hDm : Measurable fun p : ℝ × ℝ × ℝ ↦ R p.1 p.2.1 p.2.2 - L p.1 p.2.1 p.2.2 := hRm.sub hLm
  have hDm_inner : Measurable fun p : (ℝ × ℝ) × ℝ ↦ R p.1.1 p.2 p.1.2 - L p.1.1 p.2 p.1.2 :=
    hDm.comp ((measurable_fst.comp measurable_fst).prodMk
      (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))
  have hswap_zero : (∫⁻ ut : ℝ × ℝ, ∫⁻ s, R ut.1 s ut.2 - L ut.1 s ut.2 ∂μI ∂(μI.prod μI)) =
      0 := by
    calc (∫⁻ ut : ℝ × ℝ, ∫⁻ s, R ut.1 s ut.2 - L ut.1 s ut.2 ∂μI ∂(μI.prod μI))
        = ∫⁻ u, ∫⁻ t, ∫⁻ s, R u s t - L u s t ∂μI ∂μI ∂μI :=
          lintegral_prod _ (Measurable.lintegral_prod_right' hDm_inner).aemeasurable
      _ = ∫⁻ u, ∫⁻ s, ∫⁻ t, R u s t - L u s t ∂μI ∂μI ∂μI := lintegral_congr fun u ↦
          lintegral_lintegral_swap
            (hDm.comp ((measurable_const (a := u)).prodMk measurable_swap)).aemeasurable
      _ = ∫⁻ p : ℝ × ℝ × ℝ, R p.1 p.2.1 p.2.2 - L p.1 p.2.1 p.2.2 ∂(μI.prod (μI.prod μI)) := by
          rw [lintegral_prod _ hDm.aemeasurable]
          exact lintegral_congr fun u ↦ (lintegral_prod _
            (hDm.comp ((measurable_const (a := u)).prodMk measurable_id)).aemeasurable).symm
      _ = 0 := hdiff_zero
  have h0 := (lintegral_eq_zero_iff (Measurable.lintegral_prod_right' hDm_inner)).1 hswap_zero
  filter_upwards [h0] with ⟨u, t⟩ hut
  have h1 := (lintegral_eq_zero_iff (hDm.comp ((measurable_const (a := u)).prodMk
    (measurable_id.prodMk measurable_const)))).1 hut
  exact h1.mono fun s hs ↦ le_antisymm (hL_le_R u s t) (tsub_eq_zero_iff_le.1 hs)

private lemma circleRieszSet_eq_of_lintegral_eq {f g h : ℝ → ℝ≥0∞}
    (hf : Measurable f) (hg : Measurable g) (hh : Measurable h)
    (hg_per : Function.Periodic g (2 * π)) (hg_even : ∀ x, g (-x) = g x)
    (hg_strictAnti : StrictAntiOn g (Ioo 0 π))
    (h_fin_rearr : (∫⁻ x in Ioo (-π) π, ∫⁻ y in Ioo (-π) π,
      periodicSymmDecreasingRearr f x * g (x - y) * periodicSymmDecreasingRearr h y) < ∞)
    (heq : (∫⁻ x in Ioo (-π) π, ∫⁻ y in Ioo (-π) π, f x * g (x - y) * h y) =
      ∫⁻ x in Ioo (-π) π, ∫⁻ y in Ioo (-π) π,
        periodicSymmDecreasingRearr f x * g (x - y) * periodicSymmDecreasingRearr h y) :
    ∀ u ∈ Ioi (0 : ℝ), ∀ t ∈ Ioi (0 : ℝ), ∀ r ∈ Ioo 0 π,
      circleRieszSet r {x | ENNReal.ofReal u < f x} {y | ENNReal.ofReal t < h y} =
        circleRieszSet r {x | ENNReal.ofReal u < periodicSymmDecreasingRearr f x}
          {y | ENNReal.ofReal t < periodicSymmDecreasingRearr h y} := by
  have h_ae_ut := ae_level_eq_of_lintegral_eq
    (L := fun u s t ↦ circleRieszSet (circleLevelRadius g s)
      {x | ENNReal.ofReal u < f x} {y | ENNReal.ofReal t < h y})
    (R := fun u s t ↦ circleRieszSet (circleLevelRadius g s)
      {x | ENNReal.ofReal u < periodicSymmDecreasingRearr f x}
      {y | ENNReal.ofReal t < periodicSymmDecreasingRearr h y})
    (circleRieszSet_rearr_superlevel_le hf hh)
    (measurable_circleRieszSet_superlevel hg hf hh hg_per hg_even hg_strictAnti.antitoneOn)
    (measurable_circleRieszSet_superlevel hg (measurable_periodicSymmDecreasingRearr f)
      (measurable_periodicSymmDecreasingRearr h) hg_per hg_even hg_strictAnti.antitoneOn)
    (by rw [lintegral_circle_layerCake_split hg hf hh hg_per hg_even hg_strictAnti.antitoneOn,
        lintegral_circle_layerCake_split hg (measurable_periodicSymmDecreasingRearr f)
          (measurable_periodicSymmDecreasingRearr h) hg_per hg_even hg_strictAnti.antitoneOn]
        exact heq)
    (by rw [lintegral_circle_layerCake_split hg (measurable_periodicSymmDecreasingRearr f)
        (measurable_periodicSymmDecreasingRearr h) hg_per hg_even hg_strictAnti.antitoneOn]
        exact h_fin_rearr)
  have hG_ae : ∀ᵐ ut : ℝ × ℝ ∂((volume.restrict (Ioi (0 : ℝ))).prod
      (volume.restrict (Ioi (0 : ℝ)))), ∀ r ∈ Ioo 0 π,
      circleRieszSet r {x | ENNReal.ofReal ut.1 < f x} {y | ENNReal.ofReal ut.2 < h y} =
        circleRieszSet r {x | ENNReal.ofReal ut.1 < periodicSymmDecreasingRearr f x}
          {y | ENNReal.ofReal ut.2 < periodicSymmDecreasingRearr h y} :=
    h_ae_ut.mono fun ⟨_, _⟩ h_ae_s ↦ circleRieszSet_eq_of_ae_level_eq hg_strictAnti h_ae_s
  intro u hu t ht r hr
  obtain ⟨seq, hseqG, hanti1, hanti2, hb1, hb2⟩ :=
    exists_decreasing_seq_in_full_prod hG_ae hu ht
  rw [← circleRieszSet_iSup_superlevel hf hh hu ht hanti1 hanti2 hb1 hb2,
    ← circleRieszSet_iSup_superlevel (measurable_periodicSymmDecreasingRearr f)
      (measurable_periodicSymmDecreasingRearr h) hu ht hanti1 hanti2 hb1 hb2]
  exact iSup_congr fun n ↦ hseqG n r hr

end LevelEquality

/-! ### Level-Set Assembly and Main Equality Characterization -/

section MainEquality

private lemma exists_nontrivial_superlevel_of_not_ae_const {q : ℝ → ℝ≥0∞} (hq : Measurable q)
    (hnot : ¬ ∃ c : ℝ≥0∞, q =ᵐ[volume.restrict (Ioo (-π) π)] fun _ ↦ c) :
    ∃ u : ℝ, 0 < u ∧ 0 < (volume ({x | ENNReal.ofReal u < q x} ∩ Ioo (-π) π)).toReal ∧
      (volume ({x | ENNReal.ofReal u < q x} ∩ Ioo (-π) π)).toReal < 2 * π := by
  let μC : Measure ℝ := volume.restrict (Ioo (-π) π)
  have hV_top : volume (Ioo (-π) π) ≠ ∞ := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top
  have hV_2π : (volume (Ioo (-π) π)).toReal = 2 * π := by
    rw [Real.volume_Ioo, show π - -π = 2 * π by ring, ENNReal.toReal_ofReal (by positivity)]
  by_contra hnone; push Not at hnone
  have h0_or_2π : ∀ u : ℝ, 0 < u →
      μC {x | ENNReal.ofReal u < q x} = 0 ∨
      μC {x | ENNReal.ofReal u < q x} = volume (Ioo (-π) π) := fun u hu ↦ by
    let S := {x | ENNReal.ofReal u < q x} ∩ Ioo (-π) π
    have hfin : volume S ≠ ∞ := ne_top_of_le_ne_top hV_top (measure_mono inter_subset_right)
    have hle : volume S ≤ volume (Ioo (-π) π) := measure_mono inter_subset_right
    have hleR : (volume S).toReal ≤ 2 * π := by
      rw [← hV_2π]; exact ENNReal.toReal_mono hV_top hle
    rw [Measure.restrict_apply (measurableSet_lt measurable_const hq)]
    rcases le_or_gt (volume S).toReal 0 with h0 | hpos
    · left; have h0' : (volume S).toReal = 0 := le_antisymm h0 ENNReal.toReal_nonneg
      rw [← ENNReal.ofReal_toReal hfin, h0', ENNReal.ofReal_zero]
    · right; have h2π : (volume S).toReal = 2 * π := le_antisymm hleR (hnone u hu hpos)
      rw [← ENNReal.ofReal_toReal hfin, h2π, ← hV_2π, ENNReal.ofReal_toReal hV_top]
  let c₀ : ℝ≥0∞ := sSup {a : ℝ≥0∞ | ∃ u : ℚ, 0 < (u : ℝ) ∧
    a = ENNReal.ofReal u ∧ μC {x | ENNReal.ofReal u < q x} = volume (Ioo (-π) π)}
  have h_ae_ge : ∀ᵐ x ∂μC, c₀ ≤ q x := by
    rw [ae_iff]
    have hsub : {x | ¬ c₀ ≤ q x} ⊆
        ⋃ (u : ℚ) (_ : 0 < (u : ℝ) ∧
          μC {x | ENNReal.ofReal u < q x} = volume (Ioo (-π) π)),
          {x | q x ≤ ENNReal.ofReal u} := by
      intro x hx
      simp only [mem_ofPred_eq, not_le] at hx
      obtain ⟨a, ha_mem, hx_lt⟩ := lt_sSup_iff.1 hx
      rcases ha_mem with ⟨u, hu, rfl, hu_full⟩
      exact mem_iUnion.2 ⟨u, mem_iUnion.2 ⟨⟨hu, hu_full⟩, hx_lt.le⟩⟩
    refine measure_mono_null hsub (measure_iUnion_null fun u ↦ measure_iUnion_null fun hu ↦ ?_)
    have hdisj : {x | q x ≤ ENNReal.ofReal u} = ({x | ENNReal.ofReal u < q x})ᶜ := by
      ext x; simp
    rw [hdisj, measure_compl (measurableSet_lt measurable_const hq)
      (ne_top_of_le_ne_top hV_top (by
        rw [Measure.restrict_apply' measurableSet_Ioo]; exact measure_mono inter_subset_right)),
      hu.2]
    simp [μC]
  have h_ae_le : ∀ᵐ x ∂μC, q x ≤ c₀ := by
    by_cases hc_top : c₀ = ∞
    · exact .of_forall fun _ ↦ hc_top ▸ le_top
    · rw [ae_iff]
      have hsub : {x | ¬ q x ≤ c₀} ⊆
          ⋃ (u : ℚ) (_ : (0 : ℝ) < u ∧ c₀ < ENNReal.ofReal u),
            {x | ENNReal.ofReal u < q x} := by
        intro x hx
        simp only [mem_ofPred_eq, not_le] at hx
        rcases eq_or_ne (q x) ∞ with hqx_top | hqx_fin
        · have hcR : c₀.toReal < c₀.toReal + 1 := by linarith
          obtain ⟨u, hu1, _⟩ := exists_rat_btwn hcR
          have hu_pos : (0 : ℝ) < u := ENNReal.toReal_nonneg.trans_lt hu1
          refine mem_iUnion.2 ⟨u, mem_iUnion.2 ⟨⟨hu_pos, ?_⟩, ?_⟩⟩
          · rw [← ENNReal.ofReal_toReal hc_top]
            exact (ENNReal.ofReal_lt_ofReal_iff hu_pos).2 hu1
          · change ENNReal.ofReal u < q x; rw [hqx_top]; exact ENNReal.ofReal_lt_top
        · have hR : c₀.toReal < (q x).toReal := (ENNReal.toReal_lt_toReal hc_top hqx_fin).2 hx
          obtain ⟨u, hu1, hu2⟩ := exists_rat_btwn hR
          have hu_pos : (0 : ℝ) < u := ENNReal.toReal_nonneg.trans_lt hu1
          refine mem_iUnion.2 ⟨u, mem_iUnion.2 ⟨⟨hu_pos, ?_⟩, ?_⟩⟩
          · rw [← ENNReal.ofReal_toReal hc_top]
            exact (ENNReal.ofReal_lt_ofReal_iff hu_pos).2 hu1
          · change ENNReal.ofReal u < q x
            rw [← ENNReal.ofReal_toReal hqx_fin]
            exact (ENNReal.ofReal_lt_ofReal_iff (hu_pos.trans hu2)).2 hu2
      refine measure_mono_null hsub (measure_iUnion_null fun u ↦ measure_iUnion_null fun hu ↦ ?_)
      rcases h0_or_2π u hu.1 with h0 | hfull
      · exact h0
      · exfalso
        have hle : ENNReal.ofReal u ≤ c₀ := le_sSup ⟨u, hu.1, rfl, hfull⟩
        exact hu.2.not_ge hle
  exact hnot ⟨c₀, by filter_upwards [h_ae_ge, h_ae_le] with x h1 h2; exact le_antisymm h2 h1⟩

private lemma superlevel_periodicSymmDecreasingRearr_eq_Ioo {q : ℝ → ℝ≥0∞} {u : ℝ}
    (ha_pos : 0 < (volume ({y | ENNReal.ofReal u < q y} ∩ Ioo (-π) π)).toReal)
    (ha_lt : (volume ({y | ENNReal.ofReal u < q y} ∩ Ioo (-π) π)).toReal < 2 * π) :
    let a := (volume ({y | ENNReal.ofReal u < q y} ∩ Ioo (-π) π)).toReal
    {x | ENNReal.ofReal u < periodicSymmDecreasingRearr q x} ∩ Ioo (-π) π =
      Ioo (-a / 2) (a / 2) := by
  intro a
  have hfin : volume ({y | ENNReal.ofReal u < q y} ∩ Ioo (-π) π) ≠ ∞ :=
    ne_top_of_le_ne_top (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
      (measure_mono inter_subset_right)
  ext x; simp only [mem_inter_iff, mem_ofPred_eq, mem_Ioo]
  constructor
  · rintro ⟨hx1, hx2⟩
    have hlt := (lt_periodicSymmDecreasingRearr_iff_of_mem_Ioo hx2).1 hx1
    rw [← ENNReal.ofReal_toReal hfin, ENNReal.ofReal_lt_ofReal_iff ha_pos] at hlt
    simpa only [neg_div] using abs_lt.1 (by linarith : |x| < a / 2)
  · intro hx
    have hxI : x ∈ Ioo (-π) π := ⟨by linarith [hx.1, ha_lt], by linarith [hx.2, ha_lt]⟩
    refine ⟨(lt_periodicSymmDecreasingRearr_iff_of_mem_Ioo hxI).2 ?_, hxI⟩
    rw [← ENNReal.ofReal_toReal hfin, ENNReal.ofReal_lt_ofReal_iff (by linarith [hx.1, hx.2])]
    have habs : |x| < a / 2 := abs_lt.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩
    linarith

private lemma superlevel_periodicSymmDecreasingRearr_shift_iff {q : ℝ → ℝ≥0∞} {u z : ℝ}
    (ha_pos : 0 < (volume ({y | ENNReal.ofReal u < q y} ∩ Ioo (-π) π)).toReal)
    (ha_lt : (volume ({y | ENNReal.ofReal u < q y} ∩ Ioo (-π) π)).toReal < 2 * π) :
    let a := (volume ({y | ENNReal.ofReal u < q y} ∩ Ioo (-π) π)).toReal
    {x | ENNReal.ofReal u < periodicSymmDecreasingRearr q (x + z)} ∩ Ioo (-π) π =
      shiftedArc z (a / 2) ∩ Ioo (-π) π := by
  intro a
  have hfin : volume ({y | ENNReal.ofReal u < q y} ∩ Ioo (-π) π) ≠ ∞ :=
    ne_top_of_le_ne_top (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
      (measure_mono inter_subset_right)
  have hp : (0 : ℝ) < 2 * π := by positivity
  ext x; simp only [mem_inter_iff, mem_ofPred_eq, mem_shiftedArc, mem_circleArc_iff]
  refine and_congr_left fun _ ↦ ?_
  let y := toIocMod hp (-π) (x + z)
  have hy_mem : y ∈ Ioc (-π) π := by
    simpa [show -π + 2 * π = π by ring] using toIocMod_mem_Ioc hp (-π) (x + z)
  have hrearr : periodicSymmDecreasingRearr q (x + z) = periodicSymmDecreasingRearr q y := by
    rw [periodicSymmDecreasingRearr_apply, periodicSymmDecreasingRearr_apply, toIocMod_toIocMod]
  rw [hrearr]
  rcases eq_or_lt_of_le hy_mem.2 with hy_eq | hy_lt
  · have hpi_mem : y ∈ Ioc (-π) π := hy_mem
    have hnot_rearr : ¬ ENNReal.ofReal u < periodicSymmDecreasingRearr q y := by
      rw [periodicSymmDecreasingRearr_eq_of_mem_Ioc _ hpi_mem,
        lt_symmDecreasingRearr_iff, Real.volume_ball, Real.norm_eq_abs, hy_eq,
        abs_of_pos Real.pi_pos]
      intro hlt
      have hm := ENNReal.toReal_mono hfin (le_of_lt hlt)
      rw [ENNReal.toReal_ofReal (by positivity)] at hm
      linarith
    have hnot_arc : ¬ |y| < a / 2 := by rw [hy_eq, abs_of_pos Real.pi_pos]; linarith
    exact iff_of_false hnot_rearr hnot_arc
  · have hyI : y ∈ Ioo (-π) π := ⟨hy_mem.1, hy_lt⟩
    rw [lt_periodicSymmDecreasingRearr_iff_of_mem_Ioo hyI, ← ENNReal.ofReal_toReal hfin,
      ENNReal.ofReal_lt_ofReal_iff ha_pos]
    change 2 * |y| < a ↔ |y| < a / 2
    constructor <;> intro h <;> linarith

private lemma ae_eq_shift_of_superlevels {q : ℝ → ℝ≥0∞} (z : ℝ)
    (h_sup : ∀ u : ℝ, 0 < u →
      {x | ENNReal.ofReal u < q x} ∩ Ioo (-π) π =ᵐ[volume]
        {x | ENNReal.ofReal u < periodicSymmDecreasingRearr q (x + z)} ∩ Ioo (-π) π) :
    q =ᵐ[volume.restrict (Ioo (-π) π)] fun x ↦ periodicSymmDecreasingRearr q (x + z) := by
  let L : ℝ → ℝ≥0∞ := q
  let R : ℝ → ℝ≥0∞ := fun x ↦ periodicSymmDecreasingRearr q (x + z)
  have hL_ae_u : ∀ u : ℚ, 0 < (u : ℝ) →
      ∀ᵐ x ∂(volume.restrict (Ioo (-π) π)), (ENNReal.ofReal u < L x) ↔ (ENNReal.ofReal u < R x) :=
    fun u hu ↦ by
      rw [ae_restrict_iff' measurableSet_Ioo]
      filter_upwards [eventuallyEqSet_iff.mp (h_sup u hu)] with x hx hxI
      exact ⟨fun h ↦ (hx.1 ⟨h, hxI⟩).1, fun h ↦ (hx.2 ⟨h, hxI⟩).1⟩
  have h_all : ∀ᵐ x ∂(volume.restrict (Ioo (-π) π)),
      ∀ u : {u : ℚ // 0 < (u : ℝ)}, (ENNReal.ofReal u.1 < L x) ↔ (ENNReal.ofReal u.1 < R x) :=
    ae_all_iff.2 fun u ↦ hL_ae_u u.1 u.2
  have h_le_of_iff : ∀ (a b : ℝ≥0∞),
      (∀ u : ℚ, 0 < (u : ℝ) → (ENNReal.ofReal u < a → ENNReal.ofReal u < b)) → a ≤ b := by
    intro a b himp
    refine le_of_forall_lt fun t ht ↦ ?_
    by_cases ht0 : t = 0
    · rw [ht0]
      obtain ⟨u, hu_pos, hu_lt⟩ : ∃ u : ℚ, 0 < (u : ℝ) ∧ ENNReal.ofReal u < a := by
        rcases eq_or_ne a ∞ with rfl | ha_fin
        · exact ⟨1, by positivity, ENNReal.ofReal_lt_top⟩
        · obtain ⟨u, hu1, hu2⟩ := exists_rat_btwn (ENNReal.toReal_pos (ht0 ▸ ht.ne') ha_fin)
          refine ⟨u, hu1, ?_⟩
          rw [← ENNReal.ofReal_toReal ha_fin]
          exact (ENNReal.ofReal_lt_ofReal_iff (hu1.trans hu2)).2 hu2
      exact lt_of_le_of_lt zero_le (himp u hu_pos hu_lt)
    · have ht_fin : t ≠ ∞ := ht.ne_top
      have ht_pos : 0 < t.toReal := ENNReal.toReal_pos ht0 ht_fin
      obtain ⟨u, hu1, hu2⟩ : ∃ u : ℚ, t < ENNReal.ofReal u ∧ ENNReal.ofReal u < a := by
        rcases eq_or_ne a ∞ with rfl | ha_fin
        · obtain ⟨u, hu1, _⟩ := exists_rat_btwn (show t.toReal < t.toReal + 1 by linarith)
          refine ⟨u, ?_, ENNReal.ofReal_lt_top⟩
          rw [← ENNReal.ofReal_toReal ht_fin]
          exact (ENNReal.ofReal_lt_ofReal_iff (ht_pos.trans hu1)).2 hu1
        · have hR : t.toReal < a.toReal := (ENNReal.toReal_lt_toReal ht_fin ha_fin).2 ht
          obtain ⟨u, hu1, hu2⟩ := exists_rat_btwn hR
          refine ⟨u, ?_, ?_⟩
          · rw [← ENNReal.ofReal_toReal ht_fin]
            exact (ENNReal.ofReal_lt_ofReal_iff (ht_pos.trans hu1)).2 hu1
          · rw [← ENNReal.ofReal_toReal ha_fin]
            exact (ENNReal.ofReal_lt_ofReal_iff (ht_pos.trans (hu1.trans hu2))).2 hu2
      have hu0 : (0 : ℝ) < u := by
        by_contra hle; push Not at hle
        rw [ENNReal.ofReal_of_nonpos hle] at hu1
        exact not_lt_bot hu1
      exact hu1.trans (himp u hu0 hu2)
  filter_upwards [h_all] with x hx
  exact le_antisymm
    (h_le_of_iff (L x) (R x) fun u hu h ↦ (hx ⟨u, hu⟩).1 h)
    (h_le_of_iff (R x) (L x) fun u hu h ↦ (hx ⟨u, hu⟩).2 h)

/-- **Equality characterization in the Circle Riesz Rearrangement Inequality (`ℝ≥0∞` form)**:
for measurable `f, g, h : ℝ → ℝ≥0∞` where `g` is `2 * π`-periodic, even, and strictly antitone
on `(0, π)`, assuming the circle Riesz integral is finite, equality
$$\int_{-\pi}^{\pi} \int_{-\pi}^{\pi} f(x)\,g(x - y)\,h(y)\,dy\,dx
  = \int_{-\pi}^{\pi} \int_{-\pi}^{\pi} f^*(x)\,g(x - y)\,h^*(y)\,dy\,dx$$
holds if and only if either `f` is a.e. constant on `(-π, π)`, or `h` is a.e. constant on
`(-π, π)`, or there exists `z : ℝ` such that `f =ᵐ f* (· + z)` and `h =ᵐ h* (· + z)` on
`Ioo (-π) π`. -/
theorem lintegral_circle_riesz_eq_iff {f g h : ℝ → ℝ≥0∞}
    (hf : Measurable f) (hg : Measurable g) (hh : Measurable h)
    (hg_per : Function.Periodic g (2 * π)) (hg_even : ∀ x, g (-x) = g x)
    (hg_strictAnti : StrictAntiOn g (Ioo 0 π))
    (h_fin : (∫⁻ x in Ioo (-π) π, ∫⁻ y in Ioo (-π) π, f x * g (x - y) * h y) < ∞) :
    (∫⁻ x in Ioo (-π) π, ∫⁻ y in Ioo (-π) π, f x * g (x - y) * h y) =
      (∫⁻ x in Ioo (-π) π, ∫⁻ y in Ioo (-π) π,
        periodicSymmDecreasingRearr f x * g (x - y) * periodicSymmDecreasingRearr h y) ↔
    (∃ c : ℝ≥0∞, f =ᵐ[volume.restrict (Ioo (-π) π)] fun _ ↦ c) ∨
    (∃ c : ℝ≥0∞, h =ᵐ[volume.restrict (Ioo (-π) π)] fun _ ↦ c) ∨
    (∃ z : ℝ,
      f =ᵐ[volume.restrict (Ioo (-π) π)] (fun x ↦ periodicSymmDecreasingRearr f (x + z)) ∧
      h =ᵐ[volume.restrict (Ioo (-π) π)] (fun y ↦ periodicSymmDecreasingRearr h (y + z))) := by
  constructor
  · intro heq
    by_cases hf_c : ∃ c : ℝ≥0∞, f =ᵐ[volume.restrict (Ioo (-π) π)] fun _ ↦ c
    · exact Or.inl hf_c
    · by_cases hh_c : ∃ c : ℝ≥0∞, h =ᵐ[volume.restrict (Ioo (-π) π)] fun _ ↦ c
      · exact Or.inr (Or.inl hh_c)
      · right; right
        have h_fin_rearr : (∫⁻ x in Ioo (-π) π, ∫⁻ y in Ioo (-π) π,
            periodicSymmDecreasingRearr f x * g (x - y) * periodicSymmDecreasingRearr h y) < ∞ :=
          heq ▸ h_fin
        have hlevel := circleRieszSet_eq_of_lintegral_eq hf hg hh hg_per hg_even hg_strictAnti
          h_fin_rearr heq
        obtain ⟨u₀, hu₀_pos, ha₀_pos, ha₀_lt⟩ :=
          exists_nontrivial_superlevel_of_not_ae_const hf hf_c
        obtain ⟨t₀, ht₀_pos, hb₀_pos, hb₀_lt⟩ :=
          exists_nontrivial_superlevel_of_not_ae_const hh hh_c
        let A₀ := {x | ENNReal.ofReal u₀ < f x}
        let B₀ := {y | ENNReal.ofReal t₀ < h y}
        let a₀ := (volume (A₀ ∩ Ioo (-π) π)).toReal
        let b₀ := (volume (B₀ ∩ Ioo (-π) π)).toReal
        have hV_top : volume (Ioo (-π) π) ≠ ∞ := by
          rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top
        have ha₀_eq : volume (A₀ ∩ Ioo (-π) π) = ENNReal.ofReal a₀ :=
          (ENNReal.ofReal_toReal
            (ne_top_of_le_ne_top hV_top (measure_mono inter_subset_right))).symm
        have hb₀_eq : volume (B₀ ∩ Ioo (-π) π) = ENNReal.ofReal b₀ :=
          (ENNReal.ofReal_toReal
            (ne_top_of_le_ne_top hV_top (measure_mono inter_subset_right))).symm
        have heq₀ : ∀ r ∈ Ioo 0 π, circleRieszSet r A₀ B₀ =
            circleRieszSet r (Ioo (-a₀ / 2) (a₀ / 2)) (Ioo (-b₀ / 2) (b₀ / 2)) := fun r hr ↦ by
          have h1 := hlevel u₀ hu₀_pos t₀ ht₀_pos r hr
          have hA_star := superlevel_periodicSymmDecreasingRearr_eq_Ioo ha₀_pos ha₀_lt
          have hB_star := superlevel_periodicSymmDecreasingRearr_eq_Ioo hb₀_pos hb₀_lt
          refine h1.trans (circleRieszSet_congr_ae
            (EventuallyEqSet.of_eq ?_) (EventuallyEqSet.of_eq ?_))
          · rw [show {x | ENNReal.ofReal u₀ < periodicSymmDecreasingRearr f x} ∩ Ioo (-π) π =
                Ioo (-a₀ / 2) (a₀ / 2) from hA_star,
              inter_eq_left.2 (Ioo_subset_Ioo (by linarith) (by linarith))]
          · rw [show {y | ENNReal.ofReal t₀ < periodicSymmDecreasingRearr h y} ∩ Ioo (-π) π =
                Ioo (-b₀ / 2) (b₀ / 2) from hB_star,
              inter_eq_left.2 (Ioo_subset_Ioo (by linarith) (by linarith))]
        obtain ⟨z, hA₀_arc, hB₀_arc⟩ := circleRieszSet_eq_of_forall_Ioo
          (measurableSet_lt measurable_const hf) (measurableSet_lt measurable_const hh)
          ha₀_pos ha₀_lt hb₀_pos hb₀_lt ha₀_eq hb₀_eq heq₀
        have hsup_all : ∀ (q₁ q₂ : ℝ → ℝ≥0∞), Measurable q₁ → Measurable q₂ →
            ∀ (v₀ : ℝ), 0 < v₀ →
            ∀ (c₀ : ℝ), 0 < c₀ → c₀ < 2 * π →
            ({y | ENNReal.ofReal v₀ < q₂ y} ∩ Ioo (-π) π =ᵐ[volume]
              shiftedArc z (c₀ / 2) ∩ Ioo (-π) π) →
            (∀ v ∈ Ioi (0 : ℝ), ∀ r ∈ Ioo 0 π,
              circleRieszSet r {x | ENNReal.ofReal v < q₁ x} {y | ENNReal.ofReal v₀ < q₂ y} =
                circleRieszSet r {x | ENNReal.ofReal v < periodicSymmDecreasingRearr q₁ x}
                  {y | ENNReal.ofReal v₀ < periodicSymmDecreasingRearr q₂ y}) →
            ∀ v : ℝ, 0 < v →
              {x | ENNReal.ofReal v < q₁ x} ∩ Ioo (-π) π =ᵐ[volume]
                {x | ENNReal.ofReal v < periodicSymmDecreasingRearr q₁ (x + z)} ∩
                  Ioo (-π) π := by
          intro q₁ q₂ hq₁ hq₂ v₀ hv₀ c₀ hc₀_pos hc₀_lt hQ₂_arc hlev v hv
          let S₁ := {x | ENNReal.ofReal v < q₁ x}
          let S₂ := {y | ENNReal.ofReal v₀ < q₂ y}
          let a := (volume (S₁ ∩ Ioo (-π) π)).toReal
          have ha_fin : volume (S₁ ∩ Ioo (-π) π) ≠ ∞ :=
            ne_top_of_le_ne_top hV_top (measure_mono inter_subset_right)
          have ha_nn : 0 ≤ a := ENNReal.toReal_nonneg
          have ha_le : a ≤ 2 * π := by
            have hm := ENNReal.toReal_mono hV_top (measure_mono (inter_subset_right :
              S₁ ∩ Ioo (-π) π ⊆ Ioo (-π) π))
            rw [Real.volume_Ioo, show π - -π = 2 * π by ring,
              ENNReal.toReal_ofReal (by positivity)] at hm
            exact hm
          rcases eq_or_lt_of_le ha_nn with ha0 | ha_pos
          · have hv0 : volume (S₁ ∩ Ioo (-π) π) = 0 := by
              have h0' : (volume (S₁ ∩ Ioo (-π) π)).toReal = 0 := ha0.symm
              rw [← ENNReal.ofReal_toReal ha_fin, h0', ENNReal.ofReal_zero]
            have hstar_empty :
                {x | ENNReal.ofReal v < periodicSymmDecreasingRearr q₁ (x + z)} ∩ Ioo (-π) π =
                  ∅ := by
              ext x; simp only [mem_inter_iff, mem_ofPred_eq, mem_empty_iff_false, iff_false,
                not_and]
              intro hlt _; by_contra hnot
              have hm := toIocMod_mem_Ioc (by positivity : (0 : ℝ) < 2 * π) (-π) (x + z)
              rw [show -π + 2 * π = π by ring] at hm
              have hrearr : periodicSymmDecreasingRearr q₁ (x + z) =
                  periodicSymmDecreasingRearr q₁
                    (toIocMod (by positivity : (0 : ℝ) < 2 * π) (-π) (x + z)) := by
                rw [periodicSymmDecreasingRearr_apply, periodicSymmDecreasingRearr_apply,
                  toIocMod_toIocMod]
              rw [hrearr] at hlt
              rcases eq_or_lt_of_le hm.2 with heqπ | hltπ
              · have hlt' : ENNReal.ofReal v < symmDecreasingRearr volume (Ioo (-π) π) q₁ π := by
                  rw [← periodicSymmDecreasingRearr_eq_of_mem_Ioc _
                      ⟨by linarith [Real.pi_pos], le_rfl⟩, ← heqπ]
                  exact hlt
                rw [lt_symmDecreasingRearr_iff, Real.volume_ball, Real.norm_eq_abs,
                  abs_of_pos Real.pi_pos, show {y | ENNReal.ofReal v < q₁ y} ∩ Ioo (-π) π =
                    S₁ ∩ Ioo (-π) π from rfl, hv0] at hlt'
                exact not_lt_bot hlt'
              · have h_inf := (lt_periodicSymmDecreasingRearr_iff_of_mem_Ioo ⟨hm.1, hltπ⟩).1 hlt
                change volume (S₁ ∩ Ioo (-π) π) > _ at h_inf
                rw [hv0] at h_inf; exact not_lt_bot h_inf
            rw [hstar_empty, ae_eq_set]
            exact ⟨by simpa using hv0, by simp⟩
          · rcases eq_or_lt_of_le ha_le with ha2π | ha_lt
            · have hv_full : volume (S₁ ∩ Ioo (-π) π) = volume (Ioo (-π) π) := by
                rw [← ENNReal.ofReal_toReal ha_fin, Real.volume_Ioo, show π - -π = 2 * π by ring,
                  ← ha2π]
              have hS₁_full : S₁ ∩ Ioo (-π) π =ᵐ[volume] Ioo (-π) π :=
                ae_eq_of_ae_subset_of_volume_eq
                  ((measurableSet_lt measurable_const hq₁).inter measurableSet_Ioo)
                  measurableSet_Ioo hV_top (.of_forall fun _ hx ↦ hx.2) hv_full
              let S₁_star := {x | ENNReal.ofReal v < periodicSymmDecreasingRearr q₁ x}
              have hS₁_star_m : MeasurableSet S₁_star :=
                measurableSet_lt measurable_const (measurable_periodicSymmDecreasingRearr q₁)
              have hstar_vol : volume (S₁_star ∩ Ioo (-π) π) = volume (Ioo (-π) π) := by
                have heq_m :=
                  (periodicSymmDecreasingRearr_equimeasurable_Ioo q₁).measure_setOf_lt_eq
                    (ENNReal.ofReal v)
                rw [Measure.restrict_apply hS₁_star_m,
                  Measure.restrict_apply (measurableSet_lt measurable_const hq₁)] at heq_m
                exact heq_m.trans hv_full
              have hstar_full_Ioo : S₁_star ∩ Ioo (-π) π =ᵐ[volume] Ioo (-π) π :=
                ae_eq_of_ae_subset_of_volume_eq (hS₁_star_m.inter measurableSet_Ioo)
                  measurableSet_Ioo hV_top (.of_forall fun _ hx ↦ hx.2) hstar_vol
              have hstar_ind_full : S₁_star.indicator (1 : ℝ → ℝ≥0∞) =ᵐ[volume] fun _ ↦ 1 := by
                refine ae_eq_of_periodic_ae_eq_Ioo (fun x ↦ ?_) (fun _ ↦ rfl) ?_
                · have hm : x + 2 * π ∈ S₁_star ↔ x ∈ S₁_star := by
                    simp only [S₁_star, mem_ofPred_eq, periodicSymmDecreasingRearr_periodic q₁ x]
                  by_cases hx : x ∈ S₁_star <;> simp [Set.indicator, hm, hx]
                · rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
                  filter_upwards [eventuallyEqSet_iff.mp hstar_full_Ioo] with x hx hxI
                  have hx_mem : x ∈ S₁_star := (hx.2 hxI).1
                  simp [Set.indicator_of_mem hx_mem]
              have hstar_shift_ind : (fun x ↦ S₁_star.indicator (1 : ℝ → ℝ≥0∞) (x + z)) =ᵐ[volume]
                  fun _ ↦ 1 :=
                (measurePreserving_add_right volume z).quasiMeasurePreserving.ae_eq_comp
                  hstar_ind_full
              have hstar_shift_full :
                  {x | ENNReal.ofReal v < periodicSymmDecreasingRearr q₁ (x + z)} ∩
                    Ioo (-π) π =ᵐ[volume] Ioo (-π) π := by
                rw [ae_eq_set]
                rw [Filter.EventuallyEq, ae_iff] at hstar_shift_ind
                refine ⟨measure_mono_null (fun _ hx ↦ hx.2 hx.1.2) measure_empty,
                  measure_mono_null (fun x hx ↦ ?_) hstar_shift_ind⟩
                intro h
                have h0 : S₁_star.indicator (1 : ℝ → ℝ≥0∞) (x + z) = 0 :=
                  Set.indicator_of_notMem (fun hmem ↦ hx.2 ⟨hmem, hx.1⟩) (1 : ℝ → ℝ≥0∞)
                rw [h0] at h; exact zero_ne_one h
              exact hS₁_full.trans hstar_shift_full.symm
            · have ha_eq : volume (S₁ ∩ Ioo (-π) π) = ENNReal.ofReal a :=
                (ENNReal.ofReal_toReal ha_fin).symm
              have hc₀_eq : volume (S₂ ∩ Ioo (-π) π) = ENNReal.ofReal c₀ := by
                rw [measure_congr hQ₂_arc, volume_shiftedArc_inter_Ioo z (by linarith)]
                congr 1; ring
              have hc₀_vol :
                  (volume ({y | ENNReal.ofReal v₀ < q₂ y} ∩ Ioo (-π) π)).toReal = c₀ := by
                rw [hc₀_eq, ENNReal.toReal_ofReal hc₀_pos.le]
              have heq_r : ∀ r ∈ Ioo 0 π, circleRieszSet r S₁ S₂ =
                  circleRieszSet r (Ioo (-a / 2) (a / 2)) (Ioo (-c₀ / 2) (c₀ / 2)) :=
                fun r hr ↦ by
                  have h1 := hlev v hv r hr
                  have hS₁_s := superlevel_periodicSymmDecreasingRearr_eq_Ioo ha_pos ha_lt
                  have hS₂_s := superlevel_periodicSymmDecreasingRearr_eq_Ioo
                    (hc₀_vol ▸ hc₀_pos) (hc₀_vol ▸ hc₀_lt)
                  rw [hc₀_vol] at hS₂_s
                  refine h1.trans (circleRieszSet_congr_ae
                    (EventuallyEqSet.of_eq ?_) (EventuallyEqSet.of_eq ?_))
                  · rw [show {x | ENNReal.ofReal v < periodicSymmDecreasingRearr q₁ x} ∩
                          Ioo (-π) π = Ioo (-a / 2) (a / 2) from hS₁_s,
                      inter_eq_left.2 (Ioo_subset_Ioo (by linarith) (by linarith))]
                  · rw [show {y | ENNReal.ofReal v₀ < periodicSymmDecreasingRearr q₂ y} ∩
                        Ioo (-π) π = Ioo (-c₀ / 2) (c₀ / 2) from hS₂_s,
                      inter_eq_left.2 (Ioo_subset_Ioo (by linarith) (by linarith))]
              obtain ⟨z₁, hS₁_arc, hS₂_arc⟩ := circleRieszSet_eq_of_forall_Ioo
                (measurableSet_lt measurable_const hq₁) (measurableSet_lt measurable_const hq₂)
                ha_pos ha_lt hc₀_pos hc₀_lt ha_eq hc₀_eq heq_r
              have hS₂_eq_arc :
                  shiftedArc z₁ (c₀ / 2) ∩ Ioo (-π) π =ᵐ[volume]
                    shiftedArc z (c₀ / 2) ∩ Ioo (-π) π := hS₂_arc.symm.trans hQ₂_arc
              have harc_eq : shiftedArc z₁ (a / 2) = shiftedArc z (a / 2) :=
                shiftedArc_eq_of_ae_eq (by linarith) (by linarith) hS₂_eq_arc (a / 2)
              have hS₁_z : S₁ ∩ Ioo (-π) π =ᵐ[volume] shiftedArc z (a / 2) ∩ Ioo (-π) π := by
                rwa [← harc_eq]
              rw [superlevel_periodicSymmDecreasingRearr_shift_iff ha_pos ha_lt]
              exact hS₁_z
        refine ⟨z, ae_eq_shift_of_superlevels z ?_, ae_eq_shift_of_superlevels z ?_⟩
        · exact hsup_all f h hf hh t₀ ht₀_pos b₀ hb₀_pos hb₀_lt hB₀_arc
            (fun u hu r hr ↦ hlevel u hu t₀ ht₀_pos r hr)
        · refine hsup_all h f hh hf u₀ hu₀_pos a₀ ha₀_pos ha₀_lt hA₀_arc ?_
          intro t ht r hr
          rw [circleRieszSet_comm r (measurableSet_lt measurable_const hh)
              (measurableSet_lt measurable_const hf),
            circleRieszSet_comm r (measurableSet_lt measurable_const
              (measurable_periodicSymmDecreasingRearr h))
              (measurableSet_lt measurable_const (measurable_periodicSymmDecreasingRearr f))]
          exact hlevel u₀ hu₀_pos t ht r hr
  · rintro (⟨c, hf_c⟩ | ⟨c, hh_c⟩ | ⟨z, hf_z, hh_z⟩)
    · have hcongr : (∫⁻ x in Ioo (-π) π, ∫⁻ y in Ioo (-π) π, f x * g (x - y) * h y) =
          ∫⁻ x in Ioo (-π) π, ∫⁻ y in Ioo (-π) π,
            (fun _ ↦ c) x * g (x - y) * h y :=
        lintegral_congr_ae <| hf_c.mono fun x hx ↦ lintegral_congr fun y ↦ by rw [hx]
      have hcongr2 : (∫⁻ x in Ioo (-π) π, ∫⁻ y in Ioo (-π) π,
          periodicSymmDecreasingRearr f x * g (x - y) * periodicSymmDecreasingRearr h y) =
          ∫⁻ x in Ioo (-π) π, ∫⁻ y in Ioo (-π) π,
            periodicSymmDecreasingRearr (fun _ ↦ c) x * g (x - y) *
              periodicSymmDecreasingRearr h y := by
        rw [periodicSymmDecreasingRearr_congr_ae_Ioo hf_c]
      rw [hcongr, hcongr2]
      exact lintegral_circle_eq_of_const_left hg hh hg_per .rfl
    · have hcongr : (∫⁻ x in Ioo (-π) π, ∫⁻ y in Ioo (-π) π, f x * g (x - y) * h y) =
          ∫⁻ x in Ioo (-π) π, ∫⁻ y in Ioo (-π) π,
            f x * g (x - y) * (fun _ ↦ c) y :=
        lintegral_congr fun x ↦ lintegral_congr_ae <| hh_c.mono fun y hy ↦ by
          change f x * g (x - y) * h y = f x * g (x - y) * c; rw [hy]
      have hcongr2 : (∫⁻ x in Ioo (-π) π, ∫⁻ y in Ioo (-π) π,
          periodicSymmDecreasingRearr f x * g (x - y) * periodicSymmDecreasingRearr h y) =
          ∫⁻ x in Ioo (-π) π, ∫⁻ y in Ioo (-π) π,
            periodicSymmDecreasingRearr f x * g (x - y) *
              periodicSymmDecreasingRearr (fun _ ↦ c) y := by
        rw [periodicSymmDecreasingRearr_congr_ae_Ioo hh_c]
      rw [hcongr, hcongr2]
      exact lintegral_circle_eq_of_const_right hf hg measurable_const hg_per hg_even .rfl
    · exact lintegral_circle_eq_of_shift hg_per hf_z hh_z

/-- **Global periodic equality characterization in the Circle Riesz Inequality (`ℝ≥0∞` form)**:
when `f` and `h` are `2 * π`-periodic, the a.e. constancy / simultaneous-translation equality
holds globally `=ᵐ[volume]` on `ℝ`. -/
theorem lintegral_circle_riesz_eq_iff_of_periodic {f g h : ℝ → ℝ≥0∞}
    (hf : Measurable f) (hg : Measurable g) (hh : Measurable h)
    (hf_per : Function.Periodic f (2 * π)) (hh_per : Function.Periodic h (2 * π))
    (hg_per : Function.Periodic g (2 * π)) (hg_even : ∀ x, g (-x) = g x)
    (hg_strictAnti : StrictAntiOn g (Ioo 0 π))
    (h_fin : (∫⁻ x in Ioo (-π) π, ∫⁻ y in Ioo (-π) π, f x * g (x - y) * h y) < ∞) :
    (∫⁻ x in Ioo (-π) π, ∫⁻ y in Ioo (-π) π, f x * g (x - y) * h y) =
      (∫⁻ x in Ioo (-π) π, ∫⁻ y in Ioo (-π) π,
        periodicSymmDecreasingRearr f x * g (x - y) * periodicSymmDecreasingRearr h y) ↔
    (∃ c : ℝ≥0∞, f =ᵐ[volume] fun _ ↦ c) ∨
    (∃ c : ℝ≥0∞, h =ᵐ[volume] fun _ ↦ c) ∨
    (∃ z : ℝ,
      f =ᵐ[volume] (fun x ↦ periodicSymmDecreasingRearr f (x + z)) ∧
      h =ᵐ[volume] (fun y ↦ periodicSymmDecreasingRearr h (y + z))) := by
  rw [lintegral_circle_riesz_eq_iff hf hg hh hg_per hg_even hg_strictAnti h_fin]
  constructor
  · rintro (⟨c, hc⟩ | ⟨c, hc⟩ | ⟨z, hfz, hhz⟩)
    · exact Or.inl ⟨c, ae_eq_of_periodic_ae_eq_Ioo hf_per (fun _ ↦ rfl) hc⟩
    · exact Or.inr (Or.inl ⟨c, ae_eq_of_periodic_ae_eq_Ioo hh_per (fun _ ↦ rfl) hc⟩)
    · refine Or.inr (Or.inr ⟨z, ae_eq_of_periodic_ae_eq_Ioo hf_per (fun x ↦ ?_) hfz,
        ae_eq_of_periodic_ae_eq_Ioo hh_per (fun y ↦ ?_) hhz⟩)
      · rw [show x + 2 * π + z = x + z + 2 * π by ring, periodicSymmDecreasingRearr_periodic]
      · rw [show y + 2 * π + z = y + z + 2 * π by ring, periodicSymmDecreasingRearr_periodic]
  · rintro (⟨c, hc⟩ | ⟨c, hc⟩ | ⟨z, hfz, hhz⟩)
    · exact Or.inl ⟨c, ae_restrict_of_ae hc⟩
    · exact Or.inr (Or.inl ⟨c, ae_restrict_of_ae hc⟩)
    · exact Or.inr (Or.inr ⟨z, ae_restrict_of_ae hfz, ae_restrict_of_ae hhz⟩)

/-- **Equality characterization in the Circle Riesz Rearrangement Inequality (real Bochner
integral form)**: for nonnegative measurable `2 * π`-periodic `f, g, h : ℝ → ℝ` where `g` is
even and strictly decreasing on `(0, π)`, assuming joint integrability of `f(x) g(x - y) h(y)`
and `f*(x) g(x - y) h*(y)` on `(-π, π) × (-π, π)`,
$$\int_{-\pi}^{\pi} \int_{-\pi}^{\pi} f(x)\,g(x - y)\,h(y)\,dy\,dx
  = \int_{-\pi}^{\pi} \int_{-\pi}^{\pi} f^*(x)\,g(x - y)\,h^*(y)\,dy\,dx$$
holds if and only if either `f` is a.e. constant on `ℝ`, or `h` is a.e. constant on `ℝ`, or there
exists `z : ℝ` such that `f(x) = f*(x + z)` and `h(x) = h*(x + z)` for almost every `x : ℝ`. -/
theorem integral_circle_riesz_eq_iff {f g h : ℝ → ℝ}
    (hf : Measurable f) (hg : Measurable g) (hh : Measurable h)
    (hf_nn : ∀ x, 0 ≤ f x) (hg_nn : ∀ x, 0 ≤ g x) (hh_nn : ∀ x, 0 ≤ h x)
    (hf_per : Function.Periodic f (2 * π)) (hh_per : Function.Periodic h (2 * π))
    (hg_per : Function.Periodic g (2 * π)) (hg_even : ∀ x, g (-x) = g x)
    (hg_strictAnti : StrictAntiOn g (Ioo 0 π))
    (h_int : Integrable (fun p : ℝ × ℝ ↦ f p.1 * g (p.1 - p.2) * h p.2)
      ((volume.restrict (Ioo (-π) π)).prod (volume.restrict (Ioo (-π) π))))
    (h_int_rearr : Integrable (fun p : ℝ × ℝ ↦
      periodicSymmDecreasingRearrReal f p.1 * g (p.1 - p.2) *
        periodicSymmDecreasingRearrReal h p.2)
      ((volume.restrict (Ioo (-π) π)).prod (volume.restrict (Ioo (-π) π)))) :
    (∫ x in Ioo (-π) π, ∫ y in Ioo (-π) π, f x * g (x - y) * h y) =
      (∫ x in Ioo (-π) π, ∫ y in Ioo (-π) π,
        periodicSymmDecreasingRearrReal f x * g (x - y) *
          periodicSymmDecreasingRearrReal h y) ↔
    (∃ c : ℝ, f =ᵐ[volume] fun _ ↦ c) ∨
    (∃ c : ℝ, h =ᵐ[volume] fun _ ↦ c) ∨
    (∃ z : ℝ,
      f =ᵐ[volume] (fun x ↦ periodicSymmDecreasingRearrReal f (x + z)) ∧
      h =ᵐ[volume] (fun y ↦ periodicSymmDecreasingRearrReal h (y + z))) := by
  let μC : Measure ℝ := volume.restrict (Ioo (-π) π)
  have : IsFiniteMeasure μC := ⟨by simp [μC, Real.volume_Ioo]⟩
  let fE := fun z ↦ ENNReal.ofReal (f z)
  let gE := fun z ↦ ENNReal.ofReal (g z)
  let hE := fun z ↦ ENNReal.ofReal (h z)
  have hae_fin : ∀ {q : ℝ → ℝ}, Measurable q → (∀ᵐ x ∂μC,
      periodicSymmDecreasingRearr (fun z ↦ ENNReal.ofReal (q z)) x ≠ ∞) := fun {q} hq ↦ by
    let qE := fun z ↦ ENNReal.ofReal (q z)
    have h_tend : ∀ {u : ℝ → ℝ≥0∞}, Measurable u → Tendsto (fun n : ℕ ↦ μC {y | (n : ℝ≥0∞) < u y})
        atTop (𝓝 (μC {x | u x = ∞})) := fun {u} hu ↦ by
      rw [show {x | u x = ∞} = ⋂ n : ℕ, {x | (n : ℝ≥0∞) < u x} by
        ext x; simp only [mem_ofPred_eq, mem_iInter]
        exact ⟨fun h n ↦ h ▸ ENNReal.natCast_lt_top n, fun h ↦ by_contra fun hne ↦
          let ⟨n, hn⟩ := ENNReal.exists_nat_gt hne; (h n).not_ge hn.le⟩]
      exact tendsto_measure_iInter_atTop (fun n ↦ (hu measurableSet_Ioi).nullMeasurableSet)
        (fun _ _ hmn _ hx ↦ lt_of_le_of_lt (Nat.cast_le.2 hmn) (show (_ : ℝ≥0∞) < _ from hx))
        ⟨0, measure_ne_top μC _⟩
    have ht1 : Tendsto (fun n : ℕ ↦ μC {y | (n : ℝ≥0∞) < qE y}) atTop
        (𝓝 (μC {x | periodicSymmDecreasingRearr qE x = ∞})) := by
      simp_rw [show ∀ n : ℕ, μC {y | (n : ℝ≥0∞) < qE y} =
          μC {y | (n : ℝ≥0∞) < periodicSymmDecreasingRearr qE y} from fun n ↦
        ((periodicSymmDecreasingRearr_equimeasurable_Ioo qE).measure_setOf_lt_eq n).symm]
      exact h_tend (measurable_periodicSymmDecreasingRearr qE)
    have ht0 : Tendsto (fun n : ℕ ↦ μC {y | (n : ℝ≥0∞) < qE y}) atTop (𝓝 0) := by
      have h0 : {x | qE x = ∞} = ∅ := by ext y; simp [qE, ENNReal.ofReal_ne_top]
      have ht := h_tend (u := qE) (ENNReal.measurable_ofReal.comp hq); rwa [h0, measure_empty] at ht
    rw [ae_iff]; simp only [ne_eq, not_not]; exact tendsto_nhds_unique ht1 ht0
  have hae_fin_vol : ∀ {q : ℝ → ℝ}, Measurable q → (∀ᵐ x ∂volume,
      periodicSymmDecreasingRearr (fun z ↦ ENNReal.ofReal (q z)) x ≠ ∞) := fun {q} hq ↦ by
    have h0 : (fun x ↦ if periodicSymmDecreasingRearr (fun z ↦ ENNReal.ofReal (q z)) x = ∞
          then (1 : ℝ≥0∞) else 0) =ᵐ[volume] fun _ ↦ 0 := by
      refine ae_eq_of_periodic_ae_eq_Ioo (fun x ↦ ?_) (fun _ ↦ rfl) ?_
      · rw [periodicSymmDecreasingRearr_periodic]
      · filter_upwards [hae_fin hq] with x hx
        rw [ite_eq_right hx]
    filter_upwards [h0] with x hx
    intro htop
    change (if periodicSymmDecreasingRearr (fun z ↦ ENNReal.ofReal (q z)) x = ∞
      then (1 : ℝ≥0∞) else 0) = 0 at hx
    rw [ite_eq_left htop] at hx; exact one_ne_zero hx
  have htoReal_eq : ∀ (u v : ℝ → ℝ), (∀ x, 0 ≤ u x) → (∀ x, 0 ≤ v x) →
      Integrable (fun p : ℝ × ℝ ↦ u p.1 * g (p.1 - p.2) * v p.2) (μC.prod μC) →
      ((∫ x in Ioo (-π) π, ∫ y in Ioo (-π) π, u x * g (x - y) * v y) =
        (∫⁻ x in Ioo (-π) π, ∫⁻ y in Ioo (-π) π,
          ENNReal.ofReal (u x) * gE (x - y) * ENNReal.ofReal (v y)).toReal) ∧
      (∫⁻ x in Ioo (-π) π, ∫⁻ y in Ioo (-π) π,
        ENNReal.ofReal (u x) * gE (x - y) * ENNReal.ofReal (v y)) ≠ ∞ := fun u v hu hv hi ↦ by
    have hnn : ∀ p : ℝ × ℝ, 0 ≤ u p.1 * g (p.1 - p.2) * v p.2 := fun p ↦
      mul_nonneg (mul_nonneg (hu p.1) (hg_nn (p.1 - p.2))) (hv p.2)
    have hl : (∫⁻ x in Ioo (-π) π, ∫⁻ y in Ioo (-π) π,
          ENNReal.ofReal (u x) * gE (x - y) * ENNReal.ofReal (v y)) =
        ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (u p.1 * g (p.1 - p.2) * v p.2) ∂(μC.prod μC) := by
      simp_rw [show ∀ x y : ℝ, ENNReal.ofReal (u x) * gE (x - y) * ENNReal.ofReal (v y) =
        ENNReal.ofReal (u x * g (x - y) * v y) from fun x y ↦ by
          rw [ENNReal.ofReal_mul (mul_nonneg (hu x) (hg_nn (x - y))), ENNReal.ofReal_mul (hu x)]]
      exact (lintegral_prod _ (ENNReal.measurable_ofReal.comp_aemeasurable
        hi.aestronglyMeasurable.aemeasurable)).symm
    refine ⟨?_, (hl.trans_lt ((hasFiniteIntegral_iff_ofReal (.of_forall hnn)).mp
      hi.hasFiniteIntegral)).ne⟩
    rw [← integral_prod _ hi, integral_eq_lintegral_of_nonneg_ae (.of_forall hnn)
      hi.aestronglyMeasurable, hl]
  obtain ⟨hL_eq, hL_fin⟩ := htoReal_eq f h hf_nn hh_nn h_int
  obtain ⟨hR_eq, hR_fin⟩ := htoReal_eq (periodicSymmDecreasingRearrReal f)
    (periodicSymmDecreasingRearrReal h) (fun _ ↦ ENNReal.toReal_nonneg)
    (fun _ ↦ ENNReal.toReal_nonneg) h_int_rearr
  have hrearr_eq : (∫⁻ x in Ioo (-π) π, ∫⁻ y in Ioo (-π) π,
      ENNReal.ofReal (periodicSymmDecreasingRearrReal f x) * gE (x - y) *
        ENNReal.ofReal (periodicSymmDecreasingRearrReal h y)) =
      ∫⁻ x in Ioo (-π) π, ∫⁻ y in Ioo (-π) π,
        periodicSymmDecreasingRearr fE x * gE (x - y) * periodicSymmDecreasingRearr hE y :=
    lintegral_congr_ae <| (hae_fin hf).mono fun x hx ↦ lintegral_congr_ae <|
      (hae_fin hh).mono fun y hy ↦ by
        simp only [periodicSymmDecreasingRearrReal_apply, ENNReal.ofReal_toReal hx,
          ENNReal.ofReal_toReal hy, fE, hE]
  rw [hL_eq, hR_eq, hrearr_eq,
    ENNReal.toReal_eq_toReal_iff' hL_fin (hrearr_eq ▸ hR_fin)]
  have hfE_per : Function.Periodic fE (2 * π) := fun x ↦ by simp [fE, hf_per x]
  have hhE_per : Function.Periodic hE (2 * π) := fun x ↦ by simp [hE, hh_per x]
  have hgE_per : Function.Periodic gE (2 * π) := fun x ↦ by simp [gE, hg_per x]
  have hgE_even : ∀ x, gE (-x) = gE x := fun x ↦ by simp [gE, hg_even x]
  have hgE_strict : StrictAntiOn gE (Ioo 0 π) := fun x hx y hy hxy ↦
    (ENNReal.ofReal_lt_ofReal_iff ((hg_nn y).trans_lt (hg_strictAnti hx hy hxy))).2
      (hg_strictAnti hx hy hxy)
  have hiff := lintegral_circle_riesz_eq_iff_of_periodic (ENNReal.measurable_ofReal.comp hf)
    (ENNReal.measurable_ofReal.comp hg) (ENNReal.measurable_ofReal.comp hh) hfE_per hhE_per
    hgE_per hgE_even hgE_strict hL_fin.lt_top
  change (∫⁻ x in Ioo (-π) π, ∫⁻ y in Ioo (-π) π,
      (ENNReal.ofReal ∘ f) x * (ENNReal.ofReal ∘ g) (x - y) * (ENNReal.ofReal ∘ h) y) =
      ∫⁻ x in Ioo (-π) π, ∫⁻ y in Ioo (-π) π,
        periodicSymmDecreasingRearr (ENNReal.ofReal ∘ f) x * (ENNReal.ofReal ∘ g) (x - y) *
          periodicSymmDecreasingRearr (ENNReal.ofReal ∘ h) y ↔ _
  rw [hiff]
  have hconst_iff : ∀ {q : ℝ → ℝ}, (∀ x, 0 ≤ q x) →
      ((∃ c : ℝ≥0∞, ENNReal.ofReal ∘ q =ᵐ[volume] fun _ ↦ c) ↔
        ∃ c : ℝ, q =ᵐ[volume] fun _ ↦ c) := fun {q} hq_nn ↦ by
    constructor
    · rintro ⟨c, hc⟩
      have hc_fin : c ≠ ∞ := by
        obtain ⟨x, hx⟩ := hc.exists
        change ENNReal.ofReal (q x) = c at hx
        rw [← hx]; exact ENNReal.ofReal_ne_top
      refine ⟨c.toReal, hc.mono fun x hx ↦ ?_⟩
      have hx' := congrArg ENNReal.toReal hx
      dsimp only [Function.comp_def] at hx'
      rwa [ENNReal.toReal_ofReal (hq_nn x)] at hx'
    · rintro ⟨c, hc⟩; exact ⟨ENNReal.ofReal c, hc.mono fun x hx ↦ congrArg ENNReal.ofReal hx⟩
  have hae_fin_shift : ∀ {q : ℝ → ℝ} (z : ℝ), Measurable q →
      (∀ᵐ x ∂volume, periodicSymmDecreasingRearr (ENNReal.ofReal ∘ q) (x + z) ≠ ∞) :=
    fun z hq ↦ (measurePreserving_add_right volume z).quasiMeasurePreserving.ae (hae_fin_vol hq)
  constructor
  · rintro (hc | hc | ⟨z, hfz, hhz⟩)
    · exact Or.inl ((hconst_iff hf_nn).1 hc)
    · exact Or.inr (Or.inl ((hconst_iff hh_nn).1 hc))
    · refine Or.inr (Or.inr ⟨z, ?_, ?_⟩)
      · filter_upwards [hfz, hae_fin_shift z hf] with x hx _
        have hx' := congrArg ENNReal.toReal hx
        dsimp only [Function.comp_def] at hx'
        rwa [ENNReal.toReal_ofReal (hf_nn x)] at hx'
      · filter_upwards [hhz, hae_fin_shift z hh] with y hy _
        have hy' := congrArg ENNReal.toReal hy
        dsimp only [Function.comp_def] at hy'
        rwa [ENNReal.toReal_ofReal (hh_nn y)] at hy'
  · rintro (hc | hc | ⟨z, hfz, hhz⟩)
    · exact Or.inl ((hconst_iff hf_nn).2 hc)
    · exact Or.inr (Or.inl ((hconst_iff hh_nn).2 hc))
    · refine Or.inr (Or.inr ⟨z, ?_, ?_⟩)
      · filter_upwards [hfz, hae_fin_shift z hf] with x hx hx_fin
        dsimp only [Function.comp_def] at hx_fin ⊢
        rw [← ENNReal.ofReal_toReal hx_fin]; exact congrArg ENNReal.ofReal hx
      · filter_upwards [hhz, hae_fin_shift z hh] with y hy hy_fin
        dsimp only [Function.comp_def] at hy_fin ⊢
        rw [← ENNReal.ofReal_toReal hy_fin]; exact congrArg ENNReal.ofReal hy

end MainEquality

end MeasureTheory
