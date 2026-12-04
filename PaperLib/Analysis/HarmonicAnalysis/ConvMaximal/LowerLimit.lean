/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.BoundedVariation.EssentialVariation.WholeLine
public import PaperLib.Analysis.HarmonicAnalysis.ConvMaximal.Basic
public import Mathlib.Topology.Order.LeftRightLim

import Mathlib.Analysis.BoundedVariation
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.MetricSpace.Sequences
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Semicontinuity.Basic
import TauCeti.Analysis.BoundedVariation.OneDimensional.Comparison
import TauCeti.MeasureTheory.Function.Lp.Translation

/-!
# One-Dimensional Lower-Limit Representatives and Continuity of Convolution Maximal Functions

This module develops two closely connected one-dimensional regularity results linking classical
pointwise variation, distributional total variation, and convolution-type maximal operators:

1. **The lower-limit representative**: for a function `f : ℝ → ℝ`, we define
   `lowerLimitRep f x := min (Function.leftLim f x) (Function.rightLim f x)`.
   When `f` has globally bounded pointwise variation (`BoundedVariationOn f Set.univ`), its
   one-sided limits exist everywhere and `lowerLimitRep f` agrees with `f` almost everywhere
   (in particular leaving `eConvMaximal`, `convMaximal`, `eSignedConvMaximal`, `signedConvMaximal`,
   and `TauCeti.maximalFunction` invariant), does not increase pointwise variation, and achieves
   exact equality `eVariationOn (lowerLimitRep f) Set.univ = TauCeti.totalVariationOn volume ⊤ f`.
   More generally, any globally `BoundedVariationOn` function whose value at every point lies
   between its one-sided limits—and in particular any globally `BoundedVariationOn` function
   satisfying `g z = Filter.liminf g (𝓝[≠] z)` for every `z`—has classical variation equal to its
   distributional total variation.
2. **Punctured lower-limit property of 1D convolution maximal functions**: for every nonnegative
   integrable kernel `φ : ℝ → ℝ` and every locally integrable `f : ℝ → ℝ` with finite whole-line
   distributional total variation (`TauCeti.totalVariationOn volume ⊤ f ≠ ⊤`), both
   `signedConvMaximal volume φ f` and `convMaximal volume φ f` satisfy
   `u z = Filter.liminf u (𝓝[≠] z)` at every `z : ℝ`. Consequently, whenever such a maximal
   function has finite classical variation, it coincides with its own lower-limit representative and
   its classical variation equals its distributional total variation.

## Main declarations

* `PaperLib.MeasureTheory.lowerLimitRep`, `PaperLib.MeasureTheory.lowerLimitRep_def`,
  `PaperLib.MeasureTheory.lowerLimitRep_apply`: pointwise minimum of one-sided limits on `ℝ`.
* `PaperLib.MeasureTheory.lowerLimitRep_ae_eq`,
  `PaperLib.MeasureTheory.eVariationOn_lowerLimitRep_le`,
  `PaperLib.MeasureTheory.eConvMaximal_lowerLimitRep`,
  `PaperLib.MeasureTheory.convMaximal_lowerLimitRep`,
  `PaperLib.MeasureTheory.eSignedConvMaximal_lowerLimitRep`,
  `PaperLib.MeasureTheory.signedConvMaximal_lowerLimitRep`,
  `PaperLib.MeasureTheory.maximalFunction_lowerLimitRep`: almost-everywhere invariance, variation
  non-increase, and maximal-operator invariance for `lowerLimitRep`.
* `PaperLib.MeasureTheory.eVariationOn_eq_totalVariationOn_of_mem_uIcc_leftLim_rightLim`,
  `PaperLib.MeasureTheory.eVariationOn_lowerLimitRep_eq_totalVariationOn`,
  `PaperLib.MeasureTheory.eVariationOn_eq_totalVariationOn_of_eq_liminf_punctured`: exact equality
  between classical pointwise variation and whole-line distributional total variation.
* `PaperLib.MeasureTheory.signedConvMaximal_eq_liminf_punctured`,
  `PaperLib.MeasureTheory.convMaximal_eq_liminf_punctured`: punctured lower-limit identity for 1D
  signed and unsigned convolution maximal functions of finite-variation inputs.
* `PaperLib.MeasureTheory.eVariationOn_signedConvMaximal_eq_totalVariationOn_of_ne_top`,
  `PaperLib.MeasureTheory.eVariationOn_convMaximal_eq_totalVariationOn_of_ne_top`: agreement of
  classical and distributional variation for 1D convolution maximal functions of finite classical
  variation.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

namespace PaperLib.MeasureTheory

/-! ### Part 1: One-dimensional lower-limit representative -/

section LowerLimitRep

/-- The **lower-limit representative** of a function `f : ℝ → ℝ`, defined at each `x : ℝ` as the
minimum of its left and right limits:
`lowerLimitRep f x = min (Function.leftLim f x) (Function.rightLim f x)`. -/
noncomputable def lowerLimitRep (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  min (Function.leftLim f x) (Function.rightLim f x)

theorem lowerLimitRep_def (f : ℝ → ℝ) :
    lowerLimitRep f = fun x ↦ min (Function.leftLim f x) (Function.rightLim f x) := by rfl

@[grind =]
theorem lowerLimitRep_apply (f : ℝ → ℝ) (x : ℝ) :
    lowerLimitRep f x = min (Function.leftLim f x) (Function.rightLim f x) := by rfl

/-- The lower-limit representative of a constant function is that constant function. -/
@[simp]
theorem lowerLimitRep_const (c : ℝ) : lowerLimitRep (fun _ : ℝ ↦ c) = fun _ ↦ c := by
  ext x
  rw [lowerLimitRep_apply, continuousAt_const.continuousWithinAt.leftLim_eq,
    continuousAt_const.continuousWithinAt.rightLim_eq, min_self]

/-- Non-vacuity witness: the lower-limit representative of the Heaviside indicator `1_{[0, ∞)}`
takes the value `0` at `0` (whereas the indicator itself equals `1` at `0`). -/
theorem lowerLimitRep_indicator_Ici_zero :
    lowerLimitRep ((Ici (0 : ℝ)).indicator (1 : ℝ → ℝ)) 0 = 0 := by
  have hL : Tendsto ((Ici (0 : ℝ)).indicator (1 : ℝ → ℝ)) (𝓝[<] 0) (𝓝 0) :=
    tendsto_const_nhds.congr' <| by
      filter_upwards [self_mem_nhdsWithin] with x (hx : x < 0)
      exact (indicator_of_notMem (not_le.mpr hx) _).symm
  have hR : Tendsto ((Ici (0 : ℝ)).indicator (1 : ℝ → ℝ)) (𝓝[>] 0) (𝓝 1) :=
    tendsto_const_nhds.congr' <| by
      filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
      exact (indicator_of_mem (mem_Ici.mpr hx.le : x ∈ Ici (0 : ℝ)) (1 : ℝ → ℝ)).symm
  rw [lowerLimitRep_apply, leftLim_eq_of_tendsto (f := (Ici (0 : ℝ)).indicator 1) hL,
    rightLim_eq_of_tendsto (f := (Ici (0 : ℝ)).indicator 1) hR]
  norm_num

/-- At every point of continuity of `f : ℝ → ℝ`, `lowerLimitRep f x = f x`. -/
theorem lowerLimitRep_eq_of_continuousAt {f : ℝ → ℝ} {x : ℝ} (h : ContinuousAt f x) :
    lowerLimitRep f x = f x := by
  rw [lowerLimitRep_apply, h.continuousWithinAt.leftLim_eq, h.continuousWithinAt.rightLim_eq,
    min_self]

/-- For a globally bounded-variation function `f : ℝ → ℝ`, its lower-limit representative agrees
with `f` almost everywhere with respect to Lebesgue measure. -/
theorem lowerLimitRep_ae_eq {f : ℝ → ℝ} (hf : BoundedVariationOn f univ) :
    lowerLimitRep f =ᵐ[volume] f := by
  have hcont : ∀ᵐ x ∂volume, ContinuousAt f x := by
    rw [ae_iff]
    exact hf.countable_not_continuousAt.measure_zero volume
  filter_upwards [hcont] with x hx
  exact lowerLimitRep_eq_of_continuousAt hx

/-- At every `x : ℝ`, the lower-limit representative of `f` is a cluster point of `f` along `𝓝 x`.
-/
private lemma mapClusterPt_lowerLimitRep (f : ℝ → ℝ) (x : ℝ) :
    MapClusterPt (lowerLimitRep f x) (𝓝 x) f := by
  rw [lowerLimitRep_apply]
  rcases min_cases (Function.leftLim f x) (Function.rightLim f x) with ⟨hmin, _⟩ | ⟨hmin, _⟩
  · rw [hmin]
    exact (mapClusterPt_leftLim f x).mono nhdsWithin_le_nhds
  · rw [hmin]
    exact (mapClusterPt_rightLim f x).mono nhdsWithin_le_nhds

/-- If at every point `x ∈ t`, `g x` is a cluster point of `f` along `𝓝[s] x`, then
`eVariationOn g t ≤ eVariationOn f s`. -/
private lemma eVariationOn_le_of_mapClusterPt_within {f g : ℝ → ℝ} {s t : Set ℝ}
    (hg : ∀ x ∈ t, MapClusterPt (g x) (𝓝[s] x) f) :
    eVariationOn g t ≤ eVariationOn f s := by
  rw [eVariationOn.eVariationOn_eq_strictMonoOn]
  refine iSup_le fun ⟨n, u, u_mono, u_mem⟩ ↦ le_of_forall_lt fun c hc ↦ ?_
  have hcont : Continuous (fun v : ℕ → ℝ ↦ ∑ i ∈ Finset.range n, edist (v (i + 1)) (v i)) := by
    fun_prop
  have hopen_val : ∀ᶠ b : ℕ → ℝ in 𝓝 (fun i ↦ g (u i)),
      c < ∑ i ∈ Finset.range n, edist (b (i + 1)) (b i) :=
    (tendsto_order.1 (hcont.continuousAt (x := fun i ↦ g (u i))).tendsto).1 c hc
  rw [nhds_pi] at hopen_val
  obtain ⟨I, _, V, V_mem, hV⟩ := mem_pi.1 hopen_val
  have hopen_ord : ∀ᶠ b : ℕ → ℝ in 𝓝 u,
      ∀ p ∈ ((Finset.Iic n) ×ˢ (Finset.Iic n)).filter (fun p ↦ p.1 < p.2), b p.1 < b p.2 := by
    rw [Filter.eventually_all_finset]
    exact fun p hp ↦ IsOpen.mem_nhds (isOpen_lt (by fun_prop) (by fun_prop))
      (by grind [StrictMonoOn])
  rw [nhds_pi] at hopen_ord
  obtain ⟨J, _, U, U_mem, hU⟩ := mem_pi.1 hopen_ord
  choose! v hv hvs using fun i (hi : i ∈ Iic n) ↦
    ((((mapClusterPt_iff_frequently.1 (hg (u i) (u_mem i hi)) (V i) (V_mem i))).and_eventually
      (mem_nhdsWithin_of_mem_nhds (U_mem i))).and_eventually self_mem_nhdsWithin).exists
  have hc_lt : c < ∑ i ∈ Finset.range n, edist (f (v (i + 1))) (f (v i)) := by
    let f' : ℕ → ℝ := fun i ↦ if i ∈ Iic n then f (v i) else g (u i)
    rw [Finset.sum_congr rfl fun i hi ↦ show edist (f (v (i + 1))) (f (v i)) =
      edist (f' (i + 1)) (f' i) by grind]
    refine hV fun i _ ↦ ?_
    have := mem_of_mem_nhds (V_mem i); grind
  refine hc_lt.trans_le (eVariationOn.sum_le_of_monotoneOn_Iic (StrictMonoOn.monotoneOn ?_) hvs)
  let w : ℕ → ℝ := fun i ↦ if i ∈ Iic n then v i else u i
  have hw_ord := hU (show w ∈ J.pi U from fun i _ ↦ by
    dsimp only [w]; split_ifs with hi
    · exact (hv i hi).2
    · exact mem_of_mem_nhds (U_mem i))
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Iic, and_imp, Prod.forall] at hw_ord
  grind [StrictMonoOn]

/-- Passing to the lower-limit representative does not increase pointwise variation on any open
set `s ⊆ ℝ`. -/
theorem eVariationOn_lowerLimitRep_le_of_isOpen (f : ℝ → ℝ) {s : Set ℝ} (hs : IsOpen s) :
    eVariationOn (lowerLimitRep f) s ≤ eVariationOn f s := by
  refine eVariationOn_le_of_mapClusterPt_within fun x hx ↦ ?_
  rw [hs.nhdsWithin_eq hx]
  exact mapClusterPt_lowerLimitRep f x

/-- Passing to the lower-limit representative does not increase whole-line pointwise variation. -/
theorem eVariationOn_lowerLimitRep_le (f : ℝ → ℝ) :
    eVariationOn (lowerLimitRep f) univ ≤ eVariationOn f univ :=
  eVariationOn_lowerLimitRep_le_of_isOpen f isOpen_univ

/-- Replacing a globally `BoundedVariationOn` function by its lower-limit representative preserves
`eConvMaximal`. -/
theorem eConvMaximal_lowerLimitRep (φ : ℝ → ℝ) {f : ℝ → ℝ} (hf : BoundedVariationOn f univ) :
    eConvMaximal volume φ (lowerLimitRep f) = eConvMaximal volume φ f := by
  ext x
  exact eConvMaximal_congr_ae ((lowerLimitRep_ae_eq hf).mono fun _ hy ↦ by rw [hy])

/-- Replacing a globally `BoundedVariationOn` function by its lower-limit representative preserves
`convMaximal`. -/
theorem convMaximal_lowerLimitRep (φ : ℝ → ℝ) {f : ℝ → ℝ} (hf : BoundedVariationOn f univ) :
    convMaximal volume φ (lowerLimitRep f) = convMaximal volume φ f := by
  ext x
  simp only [convMaximal_def, congrFun (eConvMaximal_lowerLimitRep φ hf) x]

/-- Replacing a globally `BoundedVariationOn` function by its lower-limit representative preserves
`eSignedConvMaximal`. -/
theorem eSignedConvMaximal_lowerLimitRep (φ : ℝ → ℝ) {f : ℝ → ℝ} (hf : BoundedVariationOn f univ) :
    eSignedConvMaximal volume φ (lowerLimitRep f) = eSignedConvMaximal volume φ f := by
  ext x
  exact eSignedConvMaximal_congr_ae (lowerLimitRep_ae_eq hf)

/-- Replacing a globally `BoundedVariationOn` function by its lower-limit representative preserves
`signedConvMaximal`. -/
theorem signedConvMaximal_lowerLimitRep (φ : ℝ → ℝ) {f : ℝ → ℝ} (hf : BoundedVariationOn f univ) :
    signedConvMaximal volume φ (lowerLimitRep f) = signedConvMaximal volume φ f := by
  ext x
  simp only [signedConvMaximal_def, congrFun (eSignedConvMaximal_lowerLimitRep φ hf) x]

/-- Replacing a globally `BoundedVariationOn` function by its lower-limit representative preserves
the centered Hardy–Littlewood maximal function `TauCeti.maximalFunction`. -/
theorem maximalFunction_lowerLimitRep {f : ℝ → ℝ} (hf : BoundedVariationOn f univ) :
    TauCeti.maximalFunction volume (lowerLimitRep f) = TauCeti.maximalFunction volume f := by
  ext x
  exact TauCeti.maximalFunction_congr_ae ((lowerLimitRep_ae_eq hf).mono fun _ hy ↦ by rw [hy])

/-! ### Exact agreement of classical and distributional variation -/

/-- For a globally `BoundedVariationOn` function `f : ℝ → ℝ`, its whole-line distributional total
variation equals the classical variation of its right-limit representative `f.rightLim`. -/
private lemma totalVariationOn_top_eq_eVariationOn_rightLim {f : ℝ → ℝ}
    (hf : BoundedVariationOn f univ) :
    TauCeti.totalVariationOn volume ⊤ f = eVariationOn f.rightLim univ := by
  rw [TauCeti.totalVariationOn_top_eq_iSup_Ioo]
  have hmono : Monotone fun n : ℕ ↦ Ioo (-(n : ℝ)) (n : ℝ) := fun _ _ hmn ↦
    Ioo_subset_Ioo (neg_le_neg (Nat.cast_le.mpr hmn)) (Nat.cast_le.mpr hmn)
  have hunion : (⋃ n : ℕ, Ioo (-(n : ℝ)) (n : ℝ)) = univ := by
    ext x
    simp only [mem_iUnion, mem_Ioo, mem_univ, iff_true]
    obtain ⟨n, hn⟩ := exists_nat_gt |x|
    exact ⟨n, neg_lt_of_abs_lt hn, lt_of_abs_lt hn⟩
  simp_rw [hf.totalVariationOn_Ioo_eq_eVariationOn_rightLim]
  refine le_antisymm (iSup_le fun n ↦ eVariationOn.mono _ (subset_univ _)) ?_
  rw [← hunion, eVariationOn.eVariationOn_eq_strictMonoOn]
  refine iSup_le fun ⟨m, u, hu, hum⟩ ↦ ?_
  choose k hk using fun i : Fin (m + 1) ↦ mem_iUnion.mp (hum i (Nat.lt_succ_iff.mp i.2))
  let N : ℕ := Finset.univ.sup k
  refine le_iSup_of_le N (eVariationOn.sum_le_of_monotoneOn_Iic hu.monotoneOn fun i hi ↦ ?_)
  exact hmono (Finset.le_sup (f := k) (Finset.mem_univ (⟨i, Nat.lt_succ_of_le hi⟩ : Fin (m + 1))))
    (hk ⟨i, Nat.lt_succ_of_le hi⟩)

/-- For a globally `BoundedVariationOn` function `f : ℝ → ℝ`, its whole-line distributional total
variation is always bounded above by its classical variation `eVariationOn f univ`. -/
theorem totalVariationOn_top_le_eVariationOn {f : ℝ → ℝ} (hf : BoundedVariationOn f univ) :
    TauCeti.totalVariationOn volume ⊤ f ≤ eVariationOn f univ := by
  rw [totalVariationOn_top_eq_eVariationOn_rightLim hf]
  exact eVariationOn.eVariationOn_rightLim_le isOpen_univ

/-- For any real numbers `a, b, c` with `b ∈ uIcc a c`, the triangle inequality is an equality:
`|b - a| + |c - b| = |c - a|`. -/
private lemma abs_sub_add_abs_sub_eq_of_mem_uIcc {a b c : ℝ} (hb : b ∈ uIcc a c) :
    |b - a| + |c - b| = |c - a| := by
  rw [mem_uIcc] at hb
  rcases hb with ⟨hab, hbc⟩ | ⟨hcb, hba⟩
  · rw [abs_of_nonneg (sub_nonneg.mpr hab), abs_of_nonneg (sub_nonneg.mpr hbc),
      abs_of_nonneg (sub_nonneg.mpr (hab.trans hbc))]
    ring
  · rw [abs_of_nonpos (sub_nonpos.mpr hba), abs_of_nonpos (sub_nonpos.mpr hcb),
      abs_of_nonpos (sub_nonpos.mpr (hcb.trans hba))]
    ring

/-- Sum of `2 * n` terms paired as `(2 * i, 2 * i + 1)`. -/
private lemma sum_range_two_mul {M : Type*} [AddCommMonoid M] (a : ℕ → M) (n : ℕ) :
    ∑ k ∈ Finset.range (2 * n), a k = ∑ i ∈ Finset.range n, (a (2 * i) + a (2 * i + 1)) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
      ih, Finset.sum_range_succ, add_assoc]

/-- **Intermediate-value characterization of classical vs. distributional variation**: if
`f : ℝ → ℝ` has globally bounded pointwise variation and `f x` lies in the closed interval between
`f.leftLim x` and `f.rightLim x` at every `x : ℝ`, then its classical variation equals its
whole-line distributional total variation:
`eVariationOn f univ = TauCeti.totalVariationOn volume ⊤ f`. -/
theorem eVariationOn_eq_totalVariationOn_of_mem_uIcc_leftLim_rightLim {f : ℝ → ℝ}
    (hf : BoundedVariationOn f univ)
    (hmid : ∀ x : ℝ, f x ∈ uIcc (Function.leftLim f x) (Function.rightLim f x)) :
    eVariationOn f univ = TauCeti.totalVariationOn volume ⊤ f := by
  refine le_antisymm ?_ (totalVariationOn_top_le_eVariationOn hf)
  rw [totalVariationOn_top_eq_eVariationOn_rightLim hf, eVariationOn.eVariationOn_eq_strictMonoOn]
  refine iSup_le fun ⟨n, u, hu, _⟩ ↦ ?_
  have hlimL (x : ℝ) : Tendsto f.rightLim (𝓝[<] x) (𝓝 (Function.leftLim f x)) := by
    have h := leftLim_rightLim (hf.tendsto_leftLim x)
    rw [← h]
    exact hf.rightLim.tendsto_leftLim x
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  let gap : ℝ := Finset.inf' (Finset.range n) (Finset.nonempty_range_iff.mpr hn)
    fun i ↦ u (i + 1) - u i
  have hgap_pos : 0 < gap := by
    rw [Finset.lt_inf'_iff]
    intro i hi
    have hi_lt : i < n := Finset.mem_range.mp hi
    exact sub_pos.mpr (hu (mem_Iic.mpr hi_lt.le) (mem_Iic.mpr (Nat.succ_le_of_lt hi_lt))
      (Nat.lt_succ_self i))
  have hbound : ∀ δ ∈ Ioo 0 gap,
      edist (f.rightLim (u 0)) (f.rightLim (u 0 - δ)) +
        (∑ i ∈ Finset.range n,
          (edist (f.rightLim (u (i + 1) - δ)) (f.rightLim (u i)) +
            edist (f.rightLim (u (i + 1))) (f.rightLim (u (i + 1) - δ)))) ≤
        eVariationOn f.rightLim univ := by
    intro δ ⟨hδ_pos, hδ_lt⟩
    let w : ℕ → ℝ := fun k ↦ if Even k then u (k / 2) - δ else u (k / 2)
    have hw_mono : MonotoneOn w (Iic (2 * n + 1)) := by
      intro i hi j hj hij
      suffices hstep : ∀ k < 2 * n + 1, w k ≤ w (k + 1) by
        induction hij with
        | refl => exact le_rfl
        | @step m _ ih =>
          have hm_lt : m < 2 * n + 1 := lt_of_lt_of_le (Nat.lt_succ_self m) hj
          exact (ih (le_of_lt hm_lt)).trans (hstep m hm_lt)
      intro k hk
      dsimp only [w]
      by_cases hev : Even k
      · have hodd : ¬ Even (k + 1) := Nat.even_add_one.not.mpr (not_not.mpr hev)
        simp only [hev, hodd, ↓reduceIte]
        have hdiv : (k + 1) / 2 = k / 2 := by obtain ⟨m, rfl⟩ := hev; omega
        rw [hdiv]; linarith
      · have hev1 : Even (k + 1) := Nat.even_add_one.mpr hev
        simp only [hev, hev1, ↓reduceIte]
        have hdiv : (k + 1) / 2 = k / 2 + 1 := by
          rcases Nat.even_or_odd k with h | ⟨m, rfl⟩
          · exact absurd h hev
          · omega
        rw [hdiv]
        have hkm : k / 2 < n := by omega
        have hgap_le : gap ≤ u (k / 2 + 1) - u (k / 2) :=
          Finset.inf'_le (fun i ↦ u (i + 1) - u i) (Finset.mem_range.mpr hkm)
        linarith
    have hsum_w :
        edist (f.rightLim (u 0)) (f.rightLim (u 0 - δ)) +
          (∑ i ∈ Finset.range n,
            (edist (f.rightLim (u (i + 1) - δ)) (f.rightLim (u i)) +
              edist (f.rightLim (u (i + 1))) (f.rightLim (u (i + 1) - δ)))) =
          ∑ k ∈ Finset.range (2 * n + 1), edist (f.rightLim (w (k + 1))) (f.rightLim (w k)) := by
      rw [Finset.sum_range_succ']
      have hw0 : w 0 = u 0 - δ := by simp [w]
      have hw1 : w 1 = u 0 := by simp [w]
      rw [hw0, hw1, add_comm]
      congr 1
      symm
      rw [sum_range_two_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have ha : w (2 * i + 1) = u i := by
        dsimp only [w]
        have hodd : ¬ Even (2 * i + 1) := by simp
        simp only [hodd, ↓reduceIte]
        have : (2 * i + 1) / 2 = i := by omega
        rw [this]
      have hb : w (2 * i + 2) = u (i + 1) - δ := by
        dsimp only [w]
        have hev2 : Even (2 * i + 2) := by
          rw [show 2 * i + 2 = 2 * (i + 1) by ring]; exact even_two_mul _
        simp only [hev2, ↓reduceIte]
        have : (2 * i + 2) / 2 = i + 1 := by omega
        rw [this]
      have hc : w (2 * i + 3) = u (i + 1) := by
        dsimp only [w]
        have hodd3 : ¬ Even (2 * i + 3) := by
          rw [show 2 * i + 3 = 2 * (i + 1) + 1 by ring]; simp
        simp only [hodd3, ↓reduceIte]
        have : (2 * i + 3) / 2 = i + 1 := by omega
        rw [this]
      have hidx1 : 2 * i + 1 + 1 = 2 * i + 2 := by ring
      have hidx2 : 2 * i + 1 + 1 + 1 = 2 * i + 3 := by ring
      rw [hidx1, hidx2, ha, hb, hc]
    rw [hsum_w]
    exact eVariationOn.sum_le_of_monotoneOn_Iic hw_mono (fun _ _ ↦ mem_univ _)
  have htend : Tendsto (fun δ : ℝ ↦
      edist (f.rightLim (u 0)) (f.rightLim (u 0 - δ)) +
        (∑ i ∈ Finset.range n,
          (edist (f.rightLim (u (i + 1) - δ)) (f.rightLim (u i)) +
            edist (f.rightLim (u (i + 1))) (f.rightLim (u (i + 1) - δ))))) (𝓝[>] 0)
      (𝓝 (edist (f.rightLim (u 0)) (Function.leftLim f (u 0)) +
        (∑ i ∈ Finset.range n,
          (edist (Function.leftLim f (u (i + 1))) (f.rightLim (u i)) +
            edist (f.rightLim (u (i + 1))) (Function.leftLim f (u (i + 1))))))) := by
    have hsub (x : ℝ) : Tendsto (fun δ : ℝ ↦ x - δ) (𝓝[>] 0) (𝓝[<] x) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have h0 : Tendsto (fun δ : ℝ ↦ x - δ) (𝓝 0) (𝓝 (x - 0)) :=
          tendsto_const_nhds.sub tendsto_id
        rw [sub_zero] at h0
        exact h0.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ); exact sub_lt_self _ hδ
    refine (tendsto_const_nhds.edist ((hlimL (u 0)).comp (hsub (u 0)))).add
      (tendsto_finsetSum _ fun i _ ↦ ?_)
    have h1 := (hlimL (u (i + 1))).comp (hsub (u (i + 1)))
    exact (h1.edist tendsto_const_nhds).add (tendsto_const_nhds.edist h1)
  have hlim_le : edist (f.rightLim (u 0)) (Function.leftLim f (u 0)) +
      (∑ i ∈ Finset.range n,
        (edist (Function.leftLim f (u (i + 1))) (f.rightLim (u i)) +
          edist (f.rightLim (u (i + 1))) (Function.leftLim f (u (i + 1))))) ≤
      eVariationOn f.rightLim univ :=
    le_of_tendsto htend <| by
      filter_upwards [Ioo_mem_nhdsGT hgap_pos] with δ hδ using hbound δ hδ
  have hsplit (k : ℕ) :
      edist (f.rightLim (u k)) (Function.leftLim f (u k)) =
        edist (f (u k)) (Function.leftLim f (u k)) + edist (f.rightLim (u k)) (f (u k)) := by
    simp only [edist_dist, Real.dist_eq]
    rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _),
      abs_sub_add_abs_sub_eq_of_mem_uIcc (hmid (u k))]
  have htri (i : ℕ) :
      edist (f (u (i + 1))) (f (u i)) ≤
        edist (f.rightLim (u i)) (f (u i)) +
          edist (Function.leftLim f (u (i + 1))) (f.rightLim (u i)) +
          edist (f (u (i + 1))) (Function.leftLim f (u (i + 1))) := by
    calc edist (f (u (i + 1))) (f (u i))
        ≤ edist (f (u (i + 1))) (Function.leftLim f (u (i + 1))) +
            edist (Function.leftLim f (u (i + 1))) (f (u i)) := edist_triangle _ _ _
      _ ≤ edist (f (u (i + 1))) (Function.leftLim f (u (i + 1))) +
            (edist (Function.leftLim f (u (i + 1))) (f.rightLim (u i)) +
              edist (f.rightLim (u i)) (f (u i))) := by
          gcongr; exact edist_triangle _ _ _
      _ = edist (f.rightLim (u i)) (f (u i)) +
            edist (Function.leftLim f (u (i + 1))) (f.rightLim (u i)) +
            edist (f (u (i + 1))) (Function.leftLim f (u (i + 1))) := by ring
  refine le_trans ?_ hlim_le
  calc ∑ i ∈ Finset.range n, edist (f (u (i + 1))) (f (u i))
      ≤ ∑ i ∈ Finset.range n,
          (edist (f.rightLim (u i)) (f (u i)) +
            edist (Function.leftLim f (u (i + 1))) (f.rightLim (u i)) +
            edist (f (u (i + 1))) (Function.leftLim f (u (i + 1)))) :=
        Finset.sum_le_sum fun i _ ↦ htri i
    _ = (∑ i ∈ Finset.range n, edist (f.rightLim (u i)) (f (u i))) +
          (∑ i ∈ Finset.range n,
            (edist (Function.leftLim f (u (i + 1))) (f.rightLim (u i)) +
              edist (f (u (i + 1))) (Function.leftLim f (u (i + 1))))) := by
        simp_rw [add_assoc, Finset.sum_add_distrib]
    _ ≤ (edist (f (u 0)) (Function.leftLim f (u 0)) +
          ∑ i ∈ Finset.range n, edist (f.rightLim (u i)) (f (u i)) +
          edist (f.rightLim (u n)) (f (u n))) +
          (∑ i ∈ Finset.range n,
            (edist (Function.leftLim f (u (i + 1))) (f.rightLim (u i)) +
              edist (f (u (i + 1))) (Function.leftLim f (u (i + 1))))) := by
        gcongr
        calc ∑ i ∈ Finset.range n, edist (f.rightLim (u i)) (f (u i))
            ≤ edist (f (u 0)) (Function.leftLim f (u 0)) +
                ∑ i ∈ Finset.range n, edist (f.rightLim (u i)) (f (u i)) := le_add_self
          _ ≤ edist (f (u 0)) (Function.leftLim f (u 0)) +
                ∑ i ∈ Finset.range n, edist (f.rightLim (u i)) (f (u i)) +
                edist (f.rightLim (u n)) (f (u n)) := le_self_add
    _ = edist (f.rightLim (u 0)) (Function.leftLim f (u 0)) +
          ∑ i ∈ Finset.range n,
            (edist (Function.leftLim f (u (i + 1))) (f.rightLim (u i)) +
              edist (f.rightLim (u (i + 1))) (Function.leftLim f (u (i + 1)))) := by
        have hshift :
            (∑ i ∈ Finset.range n, edist (f.rightLim (u i)) (f (u i))) +
              edist (f.rightLim (u n)) (f (u n)) =
            edist (f.rightLim (u 0)) (f (u 0)) +
              ∑ i ∈ Finset.range n, edist (f.rightLim (u (i + 1))) (f (u (i + 1))) := by
          rw [← Finset.sum_range_succ, Finset.sum_range_succ', add_comm]
        calc (edist (f (u 0)) (Function.leftLim f (u 0)) +
                ∑ i ∈ Finset.range n, edist (f.rightLim (u i)) (f (u i)) +
                edist (f.rightLim (u n)) (f (u n))) +
              (∑ i ∈ Finset.range n,
                (edist (Function.leftLim f (u (i + 1))) (f.rightLim (u i)) +
                  edist (f (u (i + 1))) (Function.leftLim f (u (i + 1)))))
            = edist (f (u 0)) (Function.leftLim f (u 0)) +
                ((∑ i ∈ Finset.range n, edist (f.rightLim (u i)) (f (u i))) +
                  edist (f.rightLim (u n)) (f (u n))) +
                (∑ i ∈ Finset.range n,
                  (edist (Function.leftLim f (u (i + 1))) (f.rightLim (u i)) +
                    edist (f (u (i + 1))) (Function.leftLim f (u (i + 1))))) := by ring
          _ = (edist (f (u 0)) (Function.leftLim f (u 0)) + edist (f.rightLim (u 0)) (f (u 0))) +
                ((∑ i ∈ Finset.range n, edist (f.rightLim (u (i + 1))) (f (u (i + 1)))) +
                  ∑ i ∈ Finset.range n,
                    (edist (Function.leftLim f (u (i + 1))) (f.rightLim (u i)) +
                      edist (f (u (i + 1))) (Function.leftLim f (u (i + 1))))) := by
              rw [hshift]; ring
          _ = edist (f.rightLim (u 0)) (Function.leftLim f (u 0)) +
                ∑ i ∈ Finset.range n,
                  (edist (Function.leftLim f (u (i + 1))) (f.rightLim (u i)) +
                    edist (f.rightLim (u (i + 1))) (Function.leftLim f (u (i + 1)))) := by
              rw [← hsplit 0, ← Finset.sum_add_distrib]
              congr 1
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [hsplit (i + 1)]; ring

/-- For a globally `BoundedVariationOn` function `f : ℝ → ℝ`, its lower-limit representative has the
same left limit as `f` at every point. -/
theorem leftLim_lowerLimitRep {f : ℝ → ℝ} (hf : BoundedVariationOn f univ) (x : ℝ) :
    Function.leftLim (lowerLimitRep f) x = Function.leftLim f x := by
  refine leftLim_eq_of_tendsto (f := lowerLimitRep f) ?_
  have hL : Tendsto (Function.leftLim f) (𝓝[<] x) (𝓝 (Function.leftLim f x)) := by
    rw [← leftLim_leftLim (hf.tendsto_leftLim x)]
    exact hf.leftLim.tendsto_leftLim x
  have hR : Tendsto (Function.rightLim f) (𝓝[<] x) (𝓝 (Function.leftLim f x)) := by
    rw [← leftLim_rightLim (hf.tendsto_leftLim x)]
    exact hf.rightLim.tendsto_leftLim x
  simpa only [lowerLimitRep_def, min_self] using hL.min hR

/-- For a globally `BoundedVariationOn` function `f : ℝ → ℝ`, its lower-limit representative has the
same right limit as `f` at every point. -/
theorem rightLim_lowerLimitRep {f : ℝ → ℝ} (hf : BoundedVariationOn f univ) (x : ℝ) :
    Function.rightLim (lowerLimitRep f) x = Function.rightLim f x := by
  refine rightLim_eq_of_tendsto (f := lowerLimitRep f) ?_
  have hL : Tendsto (Function.leftLim f) (𝓝[>] x) (𝓝 (Function.rightLim f x)) := by
    rw [← rightLim_leftLim (hf.tendsto_rightLim x)]
    exact hf.leftLim.tendsto_rightLim x
  have hR : Tendsto (Function.rightLim f) (𝓝[>] x) (𝓝 (Function.rightLim f x)) := by
    rw [← rightLim_rightLim (hf.tendsto_rightLim x)]
    exact hf.rightLim.tendsto_rightLim x
  simpa only [lowerLimitRep_def, min_self] using hL.min hR

/-- The lower-limit representative of a globally `BoundedVariationOn` function attains the exact
whole-line distributional total variation of `f`. -/
theorem eVariationOn_lowerLimitRep_eq_totalVariationOn {f : ℝ → ℝ}
    (hf : BoundedVariationOn f univ) :
    eVariationOn (lowerLimitRep f) univ = TauCeti.totalVariationOn volume ⊤ f := by
  have hbv : BoundedVariationOn (lowerLimitRep f) univ :=
    ne_top_of_le_ne_top hf (eVariationOn_lowerLimitRep_le f)
  have heq : eVariationOn (lowerLimitRep f) univ =
      TauCeti.totalVariationOn volume ⊤ (lowerLimitRep f) := by
    refine eVariationOn_eq_totalVariationOn_of_mem_uIcc_leftLim_rightLim hbv fun x ↦ ?_
    rw [leftLim_lowerLimitRep hf x, rightLim_lowerLimitRep hf x, lowerLimitRep_apply]
    exact ⟨le_rfl, min_le_max⟩
  rw [heq]
  exact TauCeti.totalVariationOn_congr_ae (ae_restrict_of_ae (lowerLimitRep_ae_eq hf))

/-- For a globally `BoundedVariationOn` function `g : ℝ → ℝ`, the punctured `liminf` at any point
`z : ℝ` equals `lowerLimitRep g z = min (g.leftLim z) (g.rightLim z)`. -/
theorem liminf_punctured_eq_lowerLimitRep {g : ℝ → ℝ} (hg : BoundedVariationOn g univ) (z : ℝ) :
    Filter.liminf g (𝓝[≠] z) = lowerLimitRep g z := by
  have hnhds : 𝓝[≠] z = 𝓝[<] z ⊔ 𝓝[>] z := by
    rw [← nhdsWithin_union, Iio_union_Ioi]
  have hL := hg.tendsto_leftLim z
  have hR := hg.tendsto_rightLim z
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ y : ℝ, |g y| ≤ M := by
    have hfin : eVariationOn g univ ≠ ⊤ := hg
    refine ⟨|g 0| + (eVariationOn g univ).toReal, fun y ↦ ?_⟩
    have hdist : dist (g y) (g 0) ≤ (eVariationOn g univ).toReal := by
      have h1 := eVariationOn.edist_le g (mem_univ y) (mem_univ 0)
      rw [edist_dist] at h1
      exact (ENNReal.ofReal_le_iff_le_toReal hfin).mp h1
    rw [Real.dist_eq] at hdist
    linarith [abs_sub_abs_le_abs_sub (g y) (g 0)]
  have hbdd_le : IsBoundedUnder (· ≤ ·) (𝓝[≠] z) g :=
    ⟨M, Filter.eventually_map.mpr (.of_forall fun y ↦ (abs_le.mp (hM y)).2)⟩
  have hbdd_ge : IsBoundedUnder (· ≥ ·) (𝓝[≠] z) g :=
    ⟨-M, Filter.eventually_map.mpr (.of_forall fun y ↦ (abs_le.mp (hM y)).1)⟩
  have h_le : Filter.liminf g (𝓝[≠] z) ≤ lowerLimitRep g z := by
    rw [lowerLimitRep_apply, le_min_iff]
    refine ⟨?_, ?_⟩
    · rw [← hL.liminf_eq]
      exact Filter.liminf_le_liminf_of_le (hnhds ▸ le_sup_left) hbdd_ge
        hL.isBoundedUnder_le.isCobounded_ge
    · rw [← hR.liminf_eq]
      exact Filter.liminf_le_liminf_of_le (hnhds ▸ le_sup_right) hbdd_ge
        hR.isBoundedUnder_le.isCobounded_ge
  refine le_antisymm h_le ?_
  refine le_of_forall_lt fun c hc ↦ ?_
  rw [lowerLimitRep_apply, lt_min_iff] at hc
  let c' : ℝ := (c + min (Function.leftLim g z) (Function.rightLim g z)) / 2
  have hc_lt : c < c' := by dsimp [c']; linarith [lt_min hc.1 hc.2]
  have hc'_lt : c' < min (Function.leftLim g z) (Function.rightLim g z) := by
    dsimp [c']; linarith [lt_min hc.1 hc.2]
  have h1 : ∀ᶠ y in 𝓝[<] z, c' < g y := hL.eventually (Ioi_mem_nhds (lt_min_iff.mp hc'_lt).1)
  have h2 : ∀ᶠ y in 𝓝[>] z, c' < g y := hR.eventually (Ioi_mem_nhds (lt_min_iff.mp hc'_lt).2)
  have hboth : ∀ᶠ y in 𝓝[≠] z, c' ≤ g y := by
    rw [hnhds, eventually_sup]
    exact ⟨h1.mono fun _ hy ↦ hy.le, h2.mono fun _ hy ↦ hy.le⟩
  exact hc_lt.trans_le (Filter.le_liminf_of_le hbdd_le.isCobounded_ge hboth)

/-- If `g : ℝ → ℝ` has globally bounded pointwise variation and satisfies
`g z = Filter.liminf g (𝓝[≠] z)` at every `z : ℝ`, then `g = lowerLimitRep g`. -/
theorem eq_lowerLimitRep_of_eq_liminf_punctured {g : ℝ → ℝ} (hg : BoundedVariationOn g univ)
    (hlim : ∀ z : ℝ, g z = Filter.liminf g (𝓝[≠] z)) :
    g = lowerLimitRep g := by
  ext z
  rw [hlim z, liminf_punctured_eq_lowerLimitRep hg z]

/-- If `g : ℝ → ℝ` has globally bounded pointwise variation and satisfies
`g z = Filter.liminf g (𝓝[≠] z)` at every `z : ℝ`, then its classical pointwise variation equals
its whole-line distributional total variation. -/
theorem eVariationOn_eq_totalVariationOn_of_eq_liminf_punctured {g : ℝ → ℝ}
    (hg : BoundedVariationOn g univ) (hlim : ∀ z : ℝ, g z = Filter.liminf g (𝓝[≠] z)) :
    eVariationOn g univ = TauCeti.totalVariationOn volume ⊤ g := by
  have heq := eq_lowerLimitRep_of_eq_liminf_punctured hg hlim
  nth_rw 1 [heq]
  exact eVariationOn_lowerLimitRep_eq_totalVariationOn hg

end LowerLimitRep

/-! ### Part 2: Existence of a globally BV representative from finite whole-line weak variation -/

section WholeLineBVRep

/-- Every locally integrable function `f : ℝ → ℝ` with finite whole-line distributional total
variation (`TauCeti.totalVariationOn volume ⊤ f ≠ ⊤`) admits a globally `BoundedVariationOn`
representative `g : ℝ → ℝ` with `g =ᵐ[volume] f` and
`eVariationOn g univ = TauCeti.totalVariationOn volume ⊤ f`. -/
theorem exists_boundedVariationOn_ae_eq_of_totalVariationOn_ne_top {f : ℝ → ℝ}
    (hf_loc : LocallyIntegrable f volume) (hf_var : TauCeti.totalVariationOn volume ⊤ f ≠ ⊤) :
    ∃ g : ℝ → ℝ, g =ᵐ[volume] f ∧ BoundedVariationOn g univ ∧
      eVariationOn g univ = TauCeti.totalVariationOn volume ⊤ f := by
  let s : Set ℝ := approxContSet f univ
  have hvar_eq : TauCeti.totalVariationOn volume ⊤ f = eVariationOn f s :=
    TauCeti.totalVariationOn_top_eq_eVariationOn_approxContSet hf_loc
  have hbv_s : BoundedVariationOn f s := by
    rw [BoundedVariationOn, ← hvar_eq]
    exact hf_var
  have hnull : volume (univ \ s) = 0 :=
    hf_loc.aestronglyMeasurable.aemeasurable.measure_diff_approxContSet_eq_zero univ
  have hs_dense : ∀ a b : ℝ, a < b → (s ∩ Ioo a b).Nonempty := fun a b hab ↦ by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hsub : Ioo a b ⊆ univ \ s := fun z hz ↦ ⟨mem_univ z, fun hzs ↦ by
      have hmem : z ∈ s ∩ Ioo a b := ⟨hzs, hz⟩; rw [hemp] at hmem; exact hmem⟩
    have hpos : 0 < volume (Ioo a b) :=
      isOpen_Ioo.measure_pos volume ⟨(a + b) / 2, by linarith, by linarith⟩
    exact hpos.ne' (measure_mono_null hsub hnull)
  have hne_right (x : ℝ) : NeBot (𝓝[s ∩ Ioi x] x) := by
    rw [nhdsWithin_neBot]
    intro U hU
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hU
    obtain ⟨y, hys, hy_Ioo⟩ := hs_dense x (x + r) (lt_add_of_pos_right x hr)
    refine ⟨y, hball ?_, hys, hy_Ioo.1⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hy_Ioo.1)]
    linarith [hy_Ioo.2]
  let g : ℝ → ℝ := fun x ↦ limUnder (𝓝[s ∩ Ioi x] x) f
  have hg_tend (x : ℝ) : Tendsto f (𝓝[s ∩ Ioi x] x) (𝓝 (g x)) :=
    tendsto_nhds_limUnder (hbv_s.exists_tendsto_right x)
  have hg_var_le : eVariationOn g univ ≤ eVariationOn f s :=
    eVariationOn_le_of_mapClusterPt_within fun x _ ↦
      (hg_tend x).mapClusterPt.mono (nhdsWithin_mono x inter_subset_left)
  have hg_bv : BoundedVariationOn g univ := ne_top_of_le_ne_top hbv_s hg_var_le
  have hg_eq_on_s : ∀ x ∈ s, g x = f x := by
    intro x hx
    by_contra hne
    have hε : 0 < |g x - f x| / 3 := by positivity
    set ε := |g x - f x| / 3
    have ht : {z | dist (f z) (g x) < ε} ∈ 𝓝[s ∩ Ioi x] x :=
      (Metric.tendsto_nhds.mp (hg_tend x)) ε hε
    obtain ⟨U, hU, hUsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp ht
    obtain ⟨δ, hδ, hballU⟩ := Metric.mem_nhds_iff.mp hU
    have hac := (hasApproxTendstoAt_iff.mp
      (isApproxContinuousAt_iff.mp (mem_approxContSet.mp hx).2))
      (Metric.ball (f x) ε) (Metric.ball_mem_nhds (f x) hε)
    have hlt : ∀ᶠ r : ℝ in 𝓝[>] 0,
        volume ({z : ℝ | f z ∉ Metric.ball (f x) ε} ∩ closedBall x r) /
          volume (closedBall x r) < (1 / 2 : ℝ≥0∞) :=
      hac.eventually (Iio_mem_nhds (by norm_num))
    obtain ⟨r, hratio, hr_pos, hr_lt⟩ := (hlt.and (Ioo_mem_nhdsGT hδ)).exists
    have hsub : Ioc x (x + r) ∩ s ⊆ {z : ℝ | f z ∉ Metric.ball (f x) ε} ∩ closedBall x r := by
      rintro z ⟨⟨hxz, hzr⟩, hzs⟩
      have hz_ball : z ∈ Metric.ball x δ := by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hxz)]
        linarith
      have hdist_g : dist (f z) (g x) < ε := hUsub ⟨hballU hz_ball, hzs, hxz⟩
      refine ⟨?_, ?_⟩
      · intro hf_ball
        have htri : dist (g x) (f x) ≤ dist (g x) (f z) + dist (f z) (f x) :=
          dist_triangle _ _ _
        rw [dist_comm (g x) (f z), Real.dist_eq] at htri
        rw [Metric.mem_ball] at hf_ball
        have hε_eq : ε = |g x - f x| / 3 := rfl
        linarith
      · rw [Real.closedBall_eq_Icc]
        exact ⟨by linarith, hzr⟩
    have hvol_Ioc : volume (Ioc x (x + r) ∩ s) = ENNReal.ofReal r := by
      have hdiff : volume (Ioc x (x + r) \ (Ioc x (x + r) ∩ s)) = 0 :=
        measure_mono_null (t := univ \ s)
          (fun z hz ↦ ⟨mem_univ z, fun hzs ↦ hz.2 ⟨hz.1, hzs⟩⟩) hnull
      have hle1 : volume (Ioc x (x + r) ∩ s) ≤ volume (Ioc x (x + r)) :=
        measure_mono inter_subset_left
      have hle2 : volume (Ioc x (x + r)) ≤ volume (Ioc x (x + r) ∩ s) := by
        calc volume (Ioc x (x + r))
            ≤ volume ((Ioc x (x + r) ∩ s) ∪ (Ioc x (x + r) \ (Ioc x (x + r) ∩ s))) :=
              measure_mono fun z hz ↦ by
                by_cases h : z ∈ s
                · exact Or.inl ⟨hz, h⟩
                · exact Or.inr ⟨hz, fun h' ↦ h h'.2⟩
          _ ≤ volume (Ioc x (x + r) ∩ s) + volume (Ioc x (x + r) \ (Ioc x (x + r) ∩ s)) :=
              measure_union_le _ _
          _ = volume (Ioc x (x + r) ∩ s) := by rw [hdiff, add_zero]
      rw [le_antisymm hle1 hle2, Real.volume_Ioc, add_sub_cancel_left]
    have hge_half : (1 / 2 : ℝ≥0∞) ≤
        volume ({z : ℝ | f z ∉ Metric.ball (f x) ε} ∩ closedBall x r) /
          volume (closedBall x r) := by
      have hr_ne : ENNReal.ofReal r ≠ 0 := (ENNReal.ofReal_pos.mpr hr_pos).ne'
      have hhalf : ENNReal.ofReal r / ENNReal.ofReal (2 * r) = (1 / 2 : ℝ≥0∞) := by
        rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, mul_comm (2 : ℝ≥0∞),
          ENNReal.div_eq_inv_mul, ENNReal.mul_inv (Or.inl hr_ne) (Or.inl ENNReal.ofReal_ne_top),
          mul_right_comm (ENNReal.ofReal r)⁻¹ 2⁻¹ (ENNReal.ofReal r),
          ENNReal.inv_mul_cancel hr_ne ENNReal.ofReal_ne_top, one_mul, one_div]
      calc (1 / 2 : ℝ≥0∞)
          = volume (Ioc x (x + r) ∩ s) / volume (closedBall x r) := by
            rw [hvol_Ioc, Real.volume_closedBall, hhalf]
        _ ≤ _ := ENNReal.div_le_div_right (measure_mono hsub) _
    exact (hge_half.trans_lt hratio).false
  have hg_ae : g =ᵐ[volume] f := by
    have hae_s : ∀ᵐ x ∂volume, x ∈ s := by
      rw [ae_iff]
      exact measure_mono_null (t := univ \ s) (fun x hx ↦ ⟨mem_univ x, hx⟩) hnull
    filter_upwards [hae_s] with x hx using hg_eq_on_s x hx
  refine ⟨g, hg_ae, hg_bv, le_antisymm (hg_var_le.trans_eq hvar_eq.symm) ?_⟩
  rw [← TauCeti.totalVariationOn_congr_ae (ae_restrict_of_ae hg_ae)]
  exact totalVariationOn_top_le_eVariationOn hg_bv

end WholeLineBVRep

/-! ### Part 3: Punctured lower-limit property of 1D convolution maximal functions -/

section PuncturedLiminf

/-- Helper: convolution integral of `g : ℝ → ℝ` against the 1D dilation `convDilate φ r` at `x`. -/
private noncomputable def convInt1D (φ g : ℝ → ℝ) (r x : ℝ) : ℝ :=
  ∫ y, g y * convDilate φ r (x - y)

/-- Helper: integrability of `y ↦ g y * convDilate φ r (x - y)` for bounded measurable `g` and
integrable `φ ≥ 0`. -/
private lemma integrable_mul_convDilate_1D {φ g : ℝ → ℝ} (hφ_nn : ∀ y, 0 ≤ φ y)
    (hφ_int : Integrable φ volume) (hg_meas : AEStronglyMeasurable g volume)
    {M : ℝ} (hg_bdd : ∀ᵐ y ∂volume, |g y| ≤ M) {r : ℝ} (hr : 0 < r) (x : ℝ) :
    Integrable (fun y ↦ g y * convDilate φ r (x - y)) volume := by
  have hdil : Integrable (fun y ↦ convDilate φ r (x - y)) volume :=
    (integrable_convDilate hφ_int hr).comp_sub_left x
  refine (hdil.const_mul M).mono' (hg_meas.mul hdil.aestronglyMeasurable) ?_
  filter_upwards [hg_bdd] with y hy
  rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (convDilate_nonneg hφ_nn hr _)]
  exact mul_le_mul_of_nonneg_right hy (convDilate_nonneg hφ_nn hr _)

/-- Helper: uniform `L¹` continuity estimate in `(y - x) / r` for `convInt1D φ g r x`. -/
private lemma abs_convInt1D_sub_le {φ g : ℝ → ℝ} (hφ_nn : ∀ y, 0 ≤ φ y)
    (hφ_int : Integrable φ volume) (hg_meas : AEStronglyMeasurable g volume)
    {M : ℝ} (hg_bdd : ∀ᵐ y ∂volume, |g y| ≤ M)
    {r : ℝ} (hr : 0 < r) (x y : ℝ) :
    |convInt1D φ g r x - convInt1D φ g r y| ≤
      M * ∫ z, |φ z - φ (z + (y - x) / r)| := by
  have hint_x := integrable_mul_convDilate_1D hφ_nn hφ_int hg_meas hg_bdd hr x
  have hint_y := integrable_mul_convDilate_1D hφ_nn hφ_int hg_meas hg_bdd hr y
  have hdil_x : Integrable (fun t ↦ convDilate φ r (x - t)) volume :=
    (integrable_convDilate hφ_int hr).comp_sub_left x
  have hdil_y : Integrable (fun t ↦ convDilate φ r (y - t)) volume :=
    (integrable_convDilate hφ_int hr).comp_sub_left y
  have hdiff : |convInt1D φ g r x - convInt1D φ g r y| ≤
      M * ∫ t, |convDilate φ r (x - t) - convDilate φ r (y - t)| := by
    rw [convInt1D, convInt1D, ← integral_sub hint_x hint_y]
    calc |∫ t, (g t * convDilate φ r (x - t) - g t * convDilate φ r (y - t))|
        = ‖∫ t, (g t * convDilate φ r (x - t) - g t * convDilate φ r (y - t))‖ :=
          (Real.norm_eq_abs _).symm
      _ ≤ ∫ t, ‖g t * convDilate φ r (x - t) - g t * convDilate φ r (y - t)‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ t, M * |convDilate φ r (x - t) - convDilate φ r (y - t)| := by
          refine integral_mono_ae (hint_x.sub hint_y).norm ((hdil_x.sub hdil_y).norm.const_mul M) ?_
          filter_upwards [hg_bdd] with t ht
          rw [← mul_sub, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right ht (abs_nonneg _)
      _ = M * ∫ t, |convDilate φ r (x - t) - convDilate φ r (y - t)| := integral_const_mul M _
  refine hdiff.trans_eq ?_
  congr 1
  have h1 : (∫ t, |convDilate φ r (x - t) - convDilate φ r (y - t)|) =
      ∫ u, |convDilate φ r u - convDilate φ r (u + (y - x))| := by
    have hsub := integral_sub_left_eq_self
      (fun u ↦ |convDilate φ r u - convDilate φ r (u + (y - x))|) volume x
    rw [← hsub]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    dsimp only; ring_nf
  rw [h1]
  have hfun : (fun u ↦ |convDilate φ r u - convDilate φ r (u + (y - x))|) =
      fun u ↦ r⁻¹ * |φ (r⁻¹ * u) - φ (r⁻¹ * u + (y - x) / r)| := by
    ext u
    simp only [convDilate_apply, Module.finrank_self, pow_one, smul_eq_mul]
    rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hr)]
    congr 2
    rw [mul_add, div_eq_inv_mul]
  rw [hfun, integral_const_mul]
  have hscale := Measure.integral_comp_inv_smul_of_nonneg volume
    (fun z ↦ |φ z - φ (z + (y - x) / r)|) hr.le
  simp only [Module.finrank_self, pow_one, smul_eq_mul] at hscale
  rw [hscale, inv_mul_cancel_left₀ hr.ne']

/-- Helper: `convInt1D φ g r x` is uniformly bounded in `x` and `r > 0` by `M * ∫ φ`. -/
private lemma abs_convInt1D_le {φ g : ℝ → ℝ} (hφ_nn : ∀ y, 0 ≤ φ y)
    (hφ_int : Integrable φ volume) (hg_meas : AEStronglyMeasurable g volume)
    {M : ℝ} (hg_bdd : ∀ᵐ y ∂volume, |g y| ≤ M)
    {r : ℝ} (hr : 0 < r) (x : ℝ) :
    |convInt1D φ g r x| ≤ M * ∫ z, φ z := by
  have hint := integrable_mul_convDilate_1D hφ_nn hφ_int hg_meas hg_bdd hr x
  have hdil : Integrable (fun y ↦ convDilate φ r (x - y)) volume :=
    (integrable_convDilate hφ_int hr).comp_sub_left x
  calc |convInt1D φ g r x|
      = ‖∫ y, g y * convDilate φ r (x - y)‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ y, ‖g y * convDilate φ r (x - y)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ y, M * convDilate φ r (x - y) := by
        refine integral_mono_ae hint.norm (hdil.const_mul M) ?_
        filter_upwards [hg_bdd] with y hy
        rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (convDilate_nonneg hφ_nn hr _)]
        exact mul_le_mul_of_nonneg_right hy (convDilate_nonneg hφ_nn hr _)
    _ = M * ∫ z, φ z := by
        rw [integral_const_mul, integral_sub_left_eq_self (convDilate φ r) volume x,
          integral_convDilate volume φ hr]

/-- Helper: `eSignedConvMaximal` equals the real coercion of `signedConvMaximal` for bounded `g`.
-/
private lemma coe_signedConvMaximal_eq {φ g : ℝ → ℝ} (hφ_nn : ∀ y, 0 ≤ φ y)
    (hφ_int : Integrable φ volume) (hg_meas : AEStronglyMeasurable g volume)
    {M : ℝ} (hg_bdd : ∀ᵐ y ∂volume, |g y| ≤ M) (x : ℝ) :
    ((signedConvMaximal volume φ g x : ℝ) : EReal) = eSignedConvMaximal volume φ g x := by
  have hne_bot : eSignedConvMaximal volume φ g x ≠ ⊥ := by
    intro hbot
    have h1 := integral_mul_convDilate_le_eSignedConvMaximal (μ := volume) (φ := φ) (g := g)
      (x := x) one_pos
    rw [hbot] at h1
    exact EReal.coe_ne_bot _ (le_bot_iff.mp h1)
  have hne_top : eSignedConvMaximal volume φ g x ≠ ⊤ := by
    refine ne_top_of_le_ne_top (EReal.coe_ne_top (M * ∫ z, φ z))
      (eSignedConvMaximal_le fun r hr ↦ ?_)
    rw [EReal.coe_le_coe_iff]
    exact (le_abs_self _).trans (abs_convInt1D_le hφ_nn hφ_int hg_meas hg_bdd hr x)
  rw [signedConvMaximal_def]
  exact EReal.coe_toReal hne_top hne_bot

/-- Helper: real-valued upper bound `convInt1D φ g r x ≤ signedConvMaximal volume φ g x`. -/
private lemma convInt1D_le_signedConvMaximal {φ g : ℝ → ℝ} (hφ_nn : ∀ y, 0 ≤ φ y)
    (hφ_int : Integrable φ volume) (hg_meas : AEStronglyMeasurable g volume)
    {M : ℝ} (hg_bdd : ∀ᵐ y ∂volume, |g y| ≤ M) {r : ℝ} (hr : 0 < r) (x : ℝ) :
    convInt1D φ g r x ≤ signedConvMaximal volume φ g x := by
  rw [← EReal.coe_le_coe_iff, coe_signedConvMaximal_eq hφ_nn hφ_int hg_meas hg_bdd x]
  exact integral_mul_convDilate_le_eSignedConvMaximal hr

/-- Helper: real-valued strict lower bound characterization for `signedConvMaximal`. -/
private lemma exists_convInt1D_gt_of_lt_signedConvMaximal {φ g : ℝ → ℝ} (hφ_nn : ∀ y, 0 ≤ φ y)
    (hφ_int : Integrable φ volume) (hg_meas : AEStronglyMeasurable g volume)
    {M : ℝ} (hg_bdd : ∀ᵐ y ∂volume, |g y| ≤ M) {x a : ℝ}
    (ha : a < signedConvMaximal volume φ g x) :
    ∃ r > 0, a < convInt1D φ g r x := by
  have hlt : (a : EReal) < eSignedConvMaximal volume φ g x := by
    rw [← coe_signedConvMaximal_eq hφ_nn hφ_int hg_meas hg_bdd x]
    exact EReal.coe_lt_coe_iff.mpr ha
  rw [eSignedConvMaximal_def, lt_iSup_iff] at hlt
  obtain ⟨⟨r, hr⟩, h⟩ := hlt
  exact ⟨r, hr, EReal.coe_lt_coe_iff.mp h⟩

/-- Helper: `|signedConvMaximal volume φ g x| ≤ M * ∫ φ`. -/
private lemma abs_signedConvMaximal_le {φ g : ℝ → ℝ} (hφ_nn : ∀ y, 0 ≤ φ y)
    (hφ_int : Integrable φ volume) (hg_meas : AEStronglyMeasurable g volume)
    {M : ℝ} (hg_bdd : ∀ᵐ y ∂volume, |g y| ≤ M) (x : ℝ) :
    |signedConvMaximal volume φ g x| ≤ M * ∫ z, φ z := by
  rw [abs_le]
  refine ⟨?_, ?_⟩
  · have h1 := convInt1D_le_signedConvMaximal hφ_nn hφ_int hg_meas hg_bdd one_pos x
    have h2 := (abs_le.mp (abs_convInt1D_le hφ_nn hφ_int hg_meas hg_bdd one_pos x)).1
    linarith
  · rw [← EReal.coe_le_coe_iff, coe_signedConvMaximal_eq hφ_nn hφ_int hg_meas hg_bdd x]
    refine eSignedConvMaximal_le fun r hr ↦ EReal.coe_le_coe_iff.mpr ?_
    exact (le_abs_self _).trans (abs_convInt1D_le hφ_nn hφ_int hg_meas hg_bdd hr x)

/-- Helper: `signedConvMaximal volume φ g` is lower semicontinuous for bounded measurable `g`. -/
private lemma lowerSemicontinuous_signedConvMaximal_1D {φ g : ℝ → ℝ} (hφ_nn : ∀ y, 0 ≤ φ y)
    (hφ_int : Integrable φ volume) (hg_meas : AEStronglyMeasurable g volume)
    {M : ℝ} (hM : 0 ≤ M) (hg_bdd : ∀ᵐ y ∂volume, |g y| ≤ M) :
    LowerSemicontinuous (signedConvMaximal volume φ g) := by
  have hlsc := lowerSemicontinuous_eSignedConvMaximal (μ := volume) hφ_int hg_meas hM
    (hg_bdd.mono fun _ hy ↦ by simpa [Real.norm_eq_abs] using hy)
  intro x a ha
  have hlt : (a : EReal) < eSignedConvMaximal volume φ g x := by
    rw [← coe_signedConvMaximal_eq hφ_nn hφ_int hg_meas hg_bdd x]
    exact EReal.coe_lt_coe_iff.mpr ha
  filter_upwards [hlsc x (a : EReal) hlt] with y hy
  rw [← coe_signedConvMaximal_eq hφ_nn hφ_int hg_meas hg_bdd y] at hy
  exact EReal.coe_lt_coe_iff.mp hy

/-- Helper: approximate-identity convergence for a bounded measurable function `g : ℝ → ℝ`
continuous at `0`: if `x n → 0` and `r n → 0` with `r n > 0`, then
`convInt1D φ g (r n) (x n) → g 0 * ∫ z, φ z`. -/
private lemma tendsto_convInt1D_of_continuousAt_zero {φ g : ℝ → ℝ} (hφ_nn : ∀ y, 0 ≤ φ y)
    (hφ_int : Integrable φ volume) (hg_meas : AEStronglyMeasurable g volume)
    {M : ℝ} (hg_bdd : ∀ᵐ y ∂volume, |g y| ≤ M)
    (hg_cont : ContinuousAt g 0)
    {x r : ℕ → ℝ} (hx : Tendsto x atTop (𝓝 0)) (hr_pos : ∀ n, 0 < r n)
    (hr : Tendsto r atTop (𝓝 0)) :
    Tendsto (fun n ↦ convInt1D φ g (r n) (x n)) atTop (𝓝 (g 0 * ∫ z, φ z)) := by
  have hrewrite (n : ℕ) :
      convInt1D φ g (r n) (x n) = ∫ z, g (x n - r n * z) * φ z := by
    rw [convInt1D]
    have h1 : (∫ y, g y * convDilate φ (r n) (x n - y)) =
        ∫ u, g (x n - u) * convDilate φ (r n) u := by
      have hsub := integral_sub_left_eq_self
        (fun u ↦ g (x n - u) * convDilate φ (r n) u) volume (x n)
      rw [← hsub]
      refine integral_congr_ae (.of_forall fun y ↦ ?_)
      dsimp only; rw [sub_sub_cancel]
    rw [h1]
    have hfun : (fun u ↦ g (x n - u) * convDilate φ (r n) u) =
        fun u ↦ (r n)⁻¹ * (g (x n - r n * ((r n)⁻¹ * u)) * φ ((r n)⁻¹ * u)) := by
      ext u
      simp only [convDilate_apply, Module.finrank_self, pow_one, smul_eq_mul]
      rw [mul_inv_cancel_left₀ (hr_pos n).ne']
      ring
    rw [hfun, integral_const_mul]
    have hscale := Measure.integral_comp_inv_smul_of_nonneg volume
      (fun z ↦ g (x n - r n * z) * φ z) (hr_pos n).le
    simp only [Module.finrank_self, pow_one, smul_eq_mul] at hscale
    rw [hscale, inv_mul_cancel_left₀ (hr_pos n).ne']
  simp_rw [hrewrite]
  rw [← integral_const_mul]
  refine tendsto_integral_of_dominated_convergence (fun z ↦ M * φ z) ?_ (hφ_int.const_mul M) ?_ ?_
  · intro n
    have hshift : AEStronglyMeasurable (fun z ↦ g (x n - r n * z)) volume := by
      have hcomp1 : AEStronglyMeasurable (fun u ↦ g (x n - u)) volume :=
        hg_meas.comp_quasiMeasurePreserving
          (Measure.measurePreserving_sub_left volume (x n)).quasiMeasurePreserving
      have hcomp2 := hcomp1.comp_quasiMeasurePreserving
        ((Measure.quasiMeasurePreserving_smul volume (hr_pos n).ne'))
      simpa only [Function.comp_def, smul_eq_mul] using hcomp2
    exact hshift.mul hφ_int.aestronglyMeasurable
  · intro n
    have hshift_bdd : ∀ᵐ z ∂volume, |g (x n - r n * z)| ≤ M := by
      have h1 : ∀ᵐ u ∂volume, |g (x n - u)| ≤ M :=
        (Measure.measurePreserving_sub_left volume (x n)).quasiMeasurePreserving.ae hg_bdd
      have h2 := (Measure.quasiMeasurePreserving_smul volume (hr_pos n).ne').ae h1
      simpa only [smul_eq_mul] using h2
    filter_upwards [hshift_bdd] with z hz
    rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (hφ_nn z)]
    exact mul_le_mul_of_nonneg_right hz (hφ_nn z)
  · refine Eventually.of_forall fun z ↦ ?_
    have harg : Tendsto (fun n ↦ x n - r n * z) atTop (𝓝 0) := by
      simpa using hx.sub (hr.mul_const z)
    exact (hg_cont.tendsto.comp harg).mul_const (φ z)

/-- Helper: exact evaluation of `convInt1D φ (Ici 0).indicator 1 r x`:
`convInt1D φ ((Ici 0).indicator 1) r x = ∫ z in Iic (x / r), φ z`. -/
private lemma convInt1D_indicator_Ici_zero {φ : ℝ → ℝ}
    {r : ℝ} (hr : 0 < r) (x : ℝ) :
    convInt1D φ ((Ici (0 : ℝ)).indicator (1 : ℝ → ℝ)) r x = ∫ z in Iic (x / r), φ z := by
  rw [convInt1D]
  have h1 : (∫ y, (Ici (0 : ℝ)).indicator (1 : ℝ → ℝ) y * convDilate φ r (x - y)) =
      ∫ u, (Ici (0 : ℝ)).indicator (1 : ℝ → ℝ) (x - u) * convDilate φ r u := by
    have hsub := integral_sub_left_eq_self
      (fun u ↦ (Ici (0 : ℝ)).indicator (1 : ℝ → ℝ) (x - u) * convDilate φ r u) volume x
    rw [← hsub]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    dsimp only; rw [sub_sub_cancel]
  rw [h1]
  have hfun : (fun u ↦ (Ici (0 : ℝ)).indicator (1 : ℝ → ℝ) (x - u) * convDilate φ r u) =
      fun u ↦ r⁻¹ * ((Iic (x / r)).indicator φ (r⁻¹ * u)) := by
    ext u
    simp only [convDilate_apply, Module.finrank_self, pow_one, smul_eq_mul]
    have hmem : x - u ∈ Ici (0 : ℝ) ↔ r⁻¹ * u ∈ Iic (x / r) := by
      simp only [mem_Ici, mem_Iic, sub_nonneg, div_eq_inv_mul]
      exact (mul_le_mul_iff_right₀ (inv_pos.mpr hr)).symm
    by_cases hu : x - u ∈ Ici (0 : ℝ)
    · rw [indicator_of_mem hu, Pi.one_apply, one_mul, indicator_of_mem (hmem.mp hu)]
    · rw [indicator_of_notMem hu, zero_mul, indicator_of_notMem (fun h ↦ hu (hmem.mpr h)), mul_zero]
  rw [hfun, integral_const_mul]
  have hscale := Measure.integral_comp_inv_smul_of_nonneg volume
    ((Iic (x / r)).indicator φ) hr.le
  simp only [Module.finrank_self, pow_one, smul_eq_mul] at hscale
  rw [hscale, inv_mul_cancel_left₀ hr.ne', integral_indicator measurableSet_Iic]

/-- Helper: reflection equivariance for `signedConvMaximal` with reflected kernel
`φ_neg z = φ (-z)`. -/
private lemma signedConvMaximal_comp_neg (φ g : ℝ → ℝ) (x : ℝ) :
    signedConvMaximal volume (fun z ↦ φ (-z)) (fun y ↦ g (-y)) x =
      signedConvMaximal volume φ g (-x) := by
  simp only [signedConvMaximal_def, eSignedConvMaximal_def]
  congr 1
  refine iSup_congr fun ⟨t, _⟩ ↦ congrArg ((↑) : ℝ → EReal) ?_
  have hneg (y : ℝ) : convDilate (fun z ↦ φ (-z)) t (x - y) = convDilate φ t (-x - (-y)) := by
    simp only [convDilate_apply, Module.finrank_self, pow_one, smul_eq_mul]
    congr 2; ring
  simp_rw [hneg]
  exact integral_neg_eq_self (fun z ↦ g z * convDilate φ t (-x - z)) volume

/-- Helper: translation equivariance for `signedConvMaximal`. -/
private lemma signedConvMaximal_comp_add_right (φ g : ℝ → ℝ) (a x : ℝ) :
    signedConvMaximal volume φ (fun y ↦ g (y + a)) x = signedConvMaximal volume φ g (x + a) := by
  simp only [signedConvMaximal_def, eSignedConvMaximal_def]
  congr 1
  refine iSup_congr fun ⟨t, _⟩ ↦ congrArg ((↑) : ℝ → EReal) ?_
  have hsub (y : ℝ) : x + a - (y + a) = x - y := by ring
  simpa only [hsub] using
    integral_add_right_eq_self (fun y ↦ g y * convDilate φ t (x + a - y)) a

/-- Helper: a globally `BoundedVariationOn` real function is uniformly bounded pointwise. -/
private lemma exists_abs_le_of_boundedVariationOn {f : ℝ → ℝ} (hf : BoundedVariationOn f univ) :
    ∃ M ≥ 0, ∀ y : ℝ, |f y| ≤ M := by
  have hfin : eVariationOn f univ ≠ ⊤ := hf
  refine ⟨|f 0| + (eVariationOn f univ).toReal, add_nonneg (abs_nonneg _) ENNReal.toReal_nonneg,
    fun y ↦ ?_⟩
  have hdist : dist (f y) (f 0) ≤ (eVariationOn f univ).toReal := by
    have h1 := eVariationOn.edist_le f (mem_univ y) (mem_univ 0)
    rw [edist_dist] at h1
    exact (ENNReal.ofReal_le_iff_le_toReal hfin).mp h1
  rw [Real.dist_eq] at hdist
  linarith [abs_sub_abs_le_abs_sub (f y) (f 0)]

/-- Helper: small-radius case (`r n → 0`) in the punctured lower-limit proof at `0` when
`f.leftLim 0 ≤ f.rightLim 0`. -/
private lemma le_signedConvMaximal_zero_of_tendsto_zero {φ f : ℝ → ℝ}
    (hφ_nn : ∀ y, 0 ≤ φ y) (hφ_int : Integrable φ volume)
    (hf_bv : BoundedVariationOn f univ) (hjump : Function.leftLim f 0 ≤ Function.rightLim f 0)
    {M : ℝ} (hf_bdd : ∀ y : ℝ, |f y| ≤ M)
    {x r : ℕ → ℝ} {l : ℝ} (hx_neg : ∀ n, x n < 0) (hx_tend : Tendsto x atTop (𝓝 0))
    (hr_pos : ∀ n, 0 < r n) (hr0 : Tendsto r atTop (𝓝 0))
    (hconv_l : Tendsto (fun n ↦ convInt1D φ f (r n) (x n)) atTop (𝓝 l)) :
    l ≤ signedConvMaximal volume φ f 0 := by
  have hf_meas : AEStronglyMeasurable f volume := hf_bv.stronglyMeasurable.aestronglyMeasurable
  have hf_ae_bdd : ∀ᵐ y ∂volume, |f y| ≤ M := .of_forall hf_bdd
  let C : ℝ := Function.rightLim f 0 - Function.leftLim f 0
  have hC_nn : 0 ≤ C := sub_nonneg.mpr hjump
  let g : ℝ → ℝ := fun y ↦
    if y = 0 then Function.leftLim f 0
    else f y - C * (Ici (0 : ℝ)).indicator (1 : ℝ → ℝ) y
  have hne0 : ∀ᵐ y ∂volume, y ≠ (0 : ℝ) := by rw [ae_iff]; simp
  have hg_ae : (fun y ↦ C * (Ici (0 : ℝ)).indicator (1 : ℝ → ℝ) y + g y) =ᵐ[volume] f := by
    filter_upwards [hne0] with y hy
    dsimp only [g]
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hy)]; ring
  have hg_meas : AEStronglyMeasurable g volume := by
    have h1 : AEStronglyMeasurable
        (fun y ↦ f y - C * (Ici (0 : ℝ)).indicator (1 : ℝ → ℝ) y) volume :=
      hf_meas.sub ((aestronglyMeasurable_const.indicator measurableSet_Ici).const_mul C)
    refine h1.congr ?_
    filter_upwards [hne0] with y hy
    dsimp only [g]; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hy)]
  have hg_bdd : ∀ᵐ y ∂volume, |g y| ≤ M + C := by
    filter_upwards [hne0] with y hy
    dsimp only [g]; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hy)]
    have hind : |(Ici (0 : ℝ)).indicator (1 : ℝ → ℝ) y| ≤ 1 := by
      by_cases h : y ∈ Ici (0 : ℝ)
      · rw [indicator_of_mem h, Pi.one_apply, abs_one]
      · rw [indicator_of_notMem h, abs_zero]; exact zero_le_one
    calc |f y - C * (Ici (0 : ℝ)).indicator (1 : ℝ → ℝ) y|
        ≤ |f y| + |C * (Ici (0 : ℝ)).indicator (1 : ℝ → ℝ) y| := abs_sub _ _
      _ = |f y| + C * |(Ici (0 : ℝ)).indicator (1 : ℝ → ℝ) y| := by
          rw [abs_mul, abs_of_nonneg hC_nn]
      _ ≤ M + C * 1 := add_le_add (hf_bdd y) (mul_le_mul_of_nonneg_left hind hC_nn)
      _ = M + C := by ring
  have hg_cont : ContinuousAt g 0 := by
    have hnhds : 𝓝 (0 : ℝ) = 𝓝[<] 0 ⊔ 𝓝[{0}] 0 ⊔ 𝓝[>] 0 := by
      rw [← nhdsWithin_union, ← nhdsWithin_union]
      have hun : Iio (0 : ℝ) ∪ {0} ∪ Ioi 0 = univ := by
        ext y; simp only [mem_union, mem_Iio, mem_singleton_iff, mem_Ioi, mem_univ, iff_true]
        rcases lt_trichotomy y 0 with h | h | h
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr h)
        · exact Or.inr h
      rw [hun, nhdsWithin_univ]
    rw [ContinuousAt, hnhds, tendsto_sup, tendsto_sup]
    have hg0 : g 0 = Function.leftLim f 0 := by simp [g]
    rw [hg0]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · refine (hf_bv.tendsto_leftLim 0).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with y (hy : y < 0)
      dsimp only [g]
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hy.ne),
        indicator_of_notMem (not_le.mpr hy), mul_zero, sub_zero]
    · rw [nhdsWithin_singleton, tendsto_pure_left]
      exact fun s hs ↦ by rw [hg0]; exact mem_of_mem_nhds hs
    · have hR : Tendsto (fun y ↦ f y - C) (𝓝[>] 0) (𝓝 (Function.leftLim f 0)) := by
        simpa only [C, sub_sub_cancel] using (hf_bv.tendsto_rightLim 0).sub_const C
      refine hR.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
      dsimp only [g]
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hy.ne'),
        indicator_of_mem (mem_Ici.mpr hy.le : y ∈ Ici (0 : ℝ)), Pi.one_apply, mul_one]
  have hsplit (t : ℝ) (ht : 0 < t) (y : ℝ) :
      convInt1D φ f t y = C * (∫ z in Iic (y / t), φ z) + convInt1D φ g t y := by
    have h_ind_int : Integrable (fun w ↦ C * (Ici (0 : ℝ)).indicator (1 : ℝ → ℝ) w *
        convDilate φ t (y - w)) volume := by
      refine integrable_mul_convDilate_1D (M := C)
        (g := fun w ↦ C * (Ici (0 : ℝ)).indicator (1 : ℝ → ℝ) w) hφ_nn hφ_int
        (((aestronglyMeasurable_const (b := (1 : ℝ))).indicator measurableSet_Ici).const_mul C)
        (.of_forall fun w ↦ ?_) ht y
      rw [abs_mul, abs_of_nonneg hC_nn]
      by_cases hw : w ∈ Ici (0 : ℝ)
      · rw [indicator_of_mem hw, Pi.one_apply, abs_one, mul_one]
      · rw [indicator_of_notMem hw, abs_zero, mul_zero]; exact hC_nn
    have h_g_int := integrable_mul_convDilate_1D hφ_nn hφ_int hg_meas hg_bdd ht y
    rw [convInt1D]
    have hcongr : (fun w ↦ f w * convDilate φ t (y - w)) =ᵐ[volume]
        fun w ↦ C * (Ici (0 : ℝ)).indicator (1 : ℝ → ℝ) w * convDilate φ t (y - w) +
          g w * convDilate φ t (y - w) :=
      hg_ae.symm.mono fun w hw ↦ by dsimp only; rw [hw, add_mul]
    rw [integral_congr_ae hcongr, integral_add h_ind_int h_g_int]
    congr 1
    have hmul : (fun w ↦ C * (Ici (0 : ℝ)).indicator (1 : ℝ → ℝ) w * convDilate φ t (y - w)) =
        fun w ↦ C * ((Ici (0 : ℝ)).indicator (1 : ℝ → ℝ) w * convDilate φ t (y - w)) := by
      ext w; ring
    rw [hmul, integral_const_mul, ← convInt1D, convInt1D_indicator_Ici_zero ht y]
  have hl_le : l ≤ C * (∫ z in Iic (0 : ℝ), φ z) + g 0 * ∫ z, φ z := by
    have hupper : Tendsto (fun n ↦ C * (∫ z in Iic (0 : ℝ), φ z) + convInt1D φ g (r n) (x n))
        atTop (𝓝 (C * (∫ z in Iic (0 : ℝ), φ z) + g 0 * ∫ z, φ z)) :=
      tendsto_const_nhds.add
        (tendsto_convInt1D_of_continuousAt_zero hφ_nn hφ_int hg_meas
          hg_bdd hg_cont hx_tend hr_pos hr0)
    refine le_of_tendsto_of_tendsto hconv_l hupper (.of_forall fun n ↦ ?_)
    dsimp only
    rw [hsplit (r n) (hr_pos n) (x n)]
    have hint_le : ∫ z in Iic (x n / r n), φ z ≤ ∫ z in Iic (0 : ℝ), φ z :=
      setIntegral_mono_set hφ_int.integrableOn (.of_forall hφ_nn)
        (Eventually.of_forall (Iic_subset_Iic.mpr
          (div_nonpos_of_nonpos_of_nonneg (hx_neg n).le (hr_pos n).le)))
    exact add_le_add_left (mul_le_mul_of_nonneg_left hint_le hC_nn) _
  have hle_u0 : C * (∫ z in Iic (0 : ℝ), φ z) + g 0 * ∫ z, φ z ≤
      signedConvMaximal volume φ f 0 := by
    have h0_tend : Tendsto (fun n ↦ convInt1D φ f (r n) 0) atTop
        (𝓝 (C * (∫ z in Iic (0 : ℝ), φ z) + g 0 * ∫ z, φ z)) := by
      have h : Tendsto (fun n ↦ C * (∫ z in Iic (0 : ℝ), φ z) + convInt1D φ g (r n) 0) atTop
          (𝓝 (C * (∫ z in Iic (0 : ℝ), φ z) + g 0 * ∫ z, φ z)) :=
        tendsto_const_nhds.add
          (tendsto_convInt1D_of_continuousAt_zero hφ_nn hφ_int hg_meas
            hg_bdd hg_cont tendsto_const_nhds hr_pos hr0)
      refine h.congr fun n ↦ ?_
      rw [hsplit (r n) (hr_pos n) 0, zero_div]
    exact le_of_tendsto h0_tend (.of_forall fun n ↦
      convInt1D_le_signedConvMaximal hφ_nn hφ_int hf_meas hf_ae_bdd (hr_pos n) 0)
  exact hl_le.trans hle_u0

/-- Helper: large-radius case (`¬ Tendsto r atTop (𝓝 0)`) in the punctured lower-limit proof at
`0`. -/
private lemma le_signedConvMaximal_zero_of_not_tendsto_zero {φ f : ℝ → ℝ}
    (hφ_nn : ∀ y, 0 ≤ φ y) (hφ_int : Integrable φ volume)
    (hf_meas : AEStronglyMeasurable f volume)
    {M : ℝ} (hf_ae_bdd : ∀ᵐ y ∂volume, |f y| ≤ M)
    {x r : ℕ → ℝ} {l : ℝ} (hx_tend : Tendsto x atTop (𝓝 0))
    (hr_pos : ∀ n, 0 < r n) (hr_not0 : ¬ Tendsto r atTop (𝓝 0))
    (hconv_l : Tendsto (fun n ↦ convInt1D φ f (r n) (x n)) atTop (𝓝 l)) :
    l ≤ signedConvMaximal volume φ f 0 := by
  rw [Metric.tendsto_atTop] at hr_not0
  push Not at hr_not0
  obtain ⟨R, hR_pos, hfreq⟩ := hr_not0
  have hfreq' : ∃ᶠ n in atTop, R ≤ r n := by
    rw [Filter.frequently_atTop]
    intro N
    obtain ⟨n, hn, hdist⟩ := hfreq N
    refine ⟨n, hn, ?_⟩
    rwa [Real.dist_eq, sub_zero, abs_of_pos (hr_pos n)] at hdist
  obtain ⟨τ, hτ_mono, hτ_ge⟩ := Filter.extraction_of_frequently_atTop hfreq'
  have hquot : Tendsto (fun k ↦ (0 - x (τ k)) / r (τ k)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun k ↦ |x (τ k)| / R) (fun k ↦ ?_) ?_
    · rw [Real.norm_eq_abs, abs_div, zero_sub, abs_neg,
        abs_of_pos (hR_pos.trans_le (hτ_ge k))]
      exact div_le_div_of_nonneg_left (abs_nonneg _) hR_pos (hτ_ge k)
    · have hsub : Tendsto (fun k ↦ |x (τ k)|) atTop (𝓝 0) := by
        simpa using (hx_tend.comp hτ_mono.tendsto_atTop).abs
      simpa using hsub.div_const R
  have hL1 : Tendsto (fun h : ℝ ↦ ∫ z, ‖φ (z + h) - φ z‖) (𝓝 0) (𝓝 0) := by
    have hc := (hφ_int.continuous_integral_norm_translate_sub 0).tendsto 0
    have h0 : (∫ z, ‖φ (z - 0) - φ (z - 0)‖) = 0 := by simp
    rw [h0] at hc
    have hneg0 : Tendsto (fun h : ℝ ↦ -h) (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)) := by
      simpa only [neg_zero] using (continuous_neg.continuousAt (x := (0 : ℝ))).tendsto
    refine (hc.comp hneg0).congr fun h ↦ ?_
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    dsimp only
    rw [sub_neg_eq_add, sub_zero]
  have hdiff_zero :
      Tendsto (fun k ↦ |convInt1D φ f (r (τ k)) (x (τ k)) - convInt1D φ f (r (τ k)) 0|)
        atTop (𝓝 0) := by
    have hL1_comp :
        Tendsto (fun k ↦ M * ∫ z, |φ z - φ (z + (0 - x (τ k)) / r (τ k))|) atTop (𝓝 0) := by
      have hcomp := (hL1.comp hquot).const_mul M
      rw [mul_zero] at hcomp
      refine hcomp.congr fun k ↦ ?_
      congr 1
      refine integral_congr_ae (.of_forall fun z ↦ ?_)
      dsimp only
      rw [Real.norm_eq_abs, abs_sub_comm]
    exact squeeze_zero (fun _ ↦ abs_nonneg _)
      (fun k ↦ abs_convInt1D_sub_le hφ_nn hφ_int hf_meas hf_ae_bdd
        (hr_pos (τ k)) (x (τ k)) 0)
      hL1_comp
  have h0_tend : Tendsto (fun k ↦ convInt1D φ f (r (τ k)) 0) atTop (𝓝 l) := by
    have hcx : Tendsto (fun k ↦ convInt1D φ f (r (τ k)) (x (τ k))) atTop (𝓝 l) :=
      hconv_l.comp hτ_mono.tendsto_atTop
    rw [Metric.tendsto_nhds] at hcx ⊢
    intro ε hε
    have h1 := hcx (ε / 2) (half_pos hε)
    have h2 := (Metric.tendsto_nhds.mp hdiff_zero) (ε / 2) (half_pos hε)
    filter_upwards [h1, h2] with k hk1 hk2
    rw [Real.dist_eq, sub_zero, abs_abs] at hk2
    rw [Real.dist_eq] at hk1 ⊢
    have htri : |convInt1D φ f (r (τ k)) 0 - l| ≤
        |convInt1D φ f (r (τ k)) (x (τ k)) - convInt1D φ f (r (τ k)) 0| +
        |convInt1D φ f (r (τ k)) (x (τ k)) - l| := by
      calc |convInt1D φ f (r (τ k)) 0 - l|
          ≤ |convInt1D φ f (r (τ k)) 0 - convInt1D φ f (r (τ k)) (x (τ k))| +
            |convInt1D φ f (r (τ k)) (x (τ k)) - l| := abs_sub_le _ _ _
        _ = _ := by rw [abs_sub_comm (convInt1D φ f (r (τ k)) 0)]
    linarith
  exact le_of_tendsto h0_tend (.of_forall fun k ↦
    convInt1D_le_signedConvMaximal hφ_nn hφ_int hf_meas hf_ae_bdd (hr_pos (τ k)) 0)

/-- Core theorem at `z = 0` for a globally `BoundedVariationOn` function `f : ℝ → ℝ` with
nonnegative jump `f.leftLim 0 ≤ f.rightLim 0`. -/
private lemma signedConvMaximal_zero_eq_liminf_punctured_of_bv_nonneg_jump {φ f : ℝ → ℝ}
    (hφ_nn : ∀ y, 0 ≤ φ y) (hφ_int : Integrable φ volume)
    (hf_bv : BoundedVariationOn f univ) (hjump : Function.leftLim f 0 ≤ Function.rightLim f 0) :
    signedConvMaximal volume φ f 0 = Filter.liminf (signedConvMaximal volume φ f) (𝓝[≠] 0) := by
  have hf_meas : AEStronglyMeasurable f volume := hf_bv.stronglyMeasurable.aestronglyMeasurable
  obtain ⟨M, hM_pos, hf_bdd⟩ := exists_abs_le_of_boundedVariationOn hf_bv
  have hf_ae_bdd : ∀ᵐ y ∂volume, |f y| ≤ M := .of_forall hf_bdd
  set u : ℝ → ℝ := signedConvMaximal volume φ f
  have hu_bdd : ∀ x, |u x| ≤ M * ∫ z, φ z :=
    abs_signedConvMaximal_le hφ_nn hφ_int hf_meas hf_ae_bdd
  have hu_lsc : LowerSemicontinuous u :=
    lowerSemicontinuous_signedConvMaximal_1D hφ_nn hφ_int hf_meas hM_pos hf_ae_bdd
  have hu_bdd_ge_punct : IsBoundedUnder (· ≥ ·) (𝓝[≠] (0 : ℝ)) u :=
    ⟨-(M * ∫ z, φ z), Filter.eventually_map.mpr (.of_forall fun x ↦ (abs_le.mp (hu_bdd x)).1)⟩
  have hu_bdd_le_punct : IsBoundedUnder (· ≤ ·) (𝓝[≠] (0 : ℝ)) u :=
    ⟨M * ∫ z, φ z, Filter.eventually_map.mpr (.of_forall fun x ↦ (abs_le.mp (hu_bdd x)).2)⟩
  have hle_liminf : u 0 ≤ Filter.liminf u (𝓝[≠] 0) := by
    refine le_of_forall_lt fun c hc ↦ ?_
    let c' : ℝ := (c + u 0) / 2
    have hc_lt : c < c' := by dsimp [c']; linarith
    have hc'_lt : c' < u 0 := by dsimp [c']; linarith
    have hev : ∀ᶠ x in 𝓝[≠] (0 : ℝ), c' ≤ u x :=
      (hu_lsc 0 c' hc'_lt).filter_mono nhdsWithin_le_nhds |>.mono fun _ hx ↦ hx.le
    exact hc_lt.trans_le (Filter.le_liminf_of_le hu_bdd_le_punct.isCobounded_ge hev)
  refine le_antisymm hle_liminf ?_
  set L : ℝ := Filter.liminf u (𝓝[≠] 0)
  let x₀ : ℕ → ℝ := fun n ↦ -(1 / ((n : ℝ) + 1))
  have hx₀_neg (n : ℕ) : x₀ n < 0 := neg_lt_zero.mpr (by positivity)
  have hx₀_tend : Tendsto x₀ atTop (𝓝 0) := by
    simpa only [x₀, neg_zero] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).neg
  have hbdd_u : ∀ n, u (x₀ n) ∈ Icc (-(M * ∫ z, φ z)) (M * ∫ z, φ z) := fun n ↦
    abs_le.mp (hu_bdd (x₀ n))
  obtain ⟨l, _, σ, hσ_mono, hσ_tend'⟩ := isCompact_Icc.tendsto_subseq hbdd_u
  let x : ℕ → ℝ := x₀ ∘ σ
  have hσ_tend : Tendsto (fun n ↦ u (x n)) atTop (𝓝 l) := hσ_tend'
  have hx_neg (n : ℕ) : x n < 0 := hx₀_neg (σ n)
  have hx_tend : Tendsto x atTop (𝓝 0) := hx₀_tend.comp hσ_mono.tendsto_atTop
  have hx_punct : Tendsto x atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hx_tend
      (.of_forall fun n ↦ (hx_neg n).ne)
  have hL_le_l : L ≤ l := by
    have hbdd_map : IsBoundedUnder (· ≤ ·) (Filter.map x atTop) u :=
      ⟨M * ∫ z, φ z, Filter.eventually_map.mpr (.of_forall fun y ↦ (abs_le.mp (hu_bdd y)).2)⟩
    have h1 : Filter.liminf u (𝓝[≠] 0) ≤ Filter.liminf u (Filter.map x atTop) :=
      Filter.liminf_le_liminf_of_le hx_punct hu_bdd_ge_punct hbdd_map.isCobounded_ge
    rw [← Filter.liminf_comp] at h1
    change L ≤ Filter.liminf (fun n ↦ u (x n)) atTop at h1
    rwa [hσ_tend.liminf_eq] at h1
  have hex_r (n : ℕ) : ∃ r > 0, u (x n) - 1 / ((n : ℝ) + 1) < convInt1D φ f r (x n) :=
    exists_convInt1D_gt_of_lt_signedConvMaximal hφ_nn hφ_int hf_meas hf_ae_bdd
      (sub_lt_self _ (by positivity))
  choose r hr_pos hr_gt using hex_r
  have hconv_l : Tendsto (fun n ↦ convInt1D φ f (r n) (x n)) atTop (𝓝 l) := by
    have hlo : Tendsto (fun n ↦ u (x n) - 1 / ((n : ℝ) + 1)) atTop (𝓝 l) := by
      simpa only [sub_zero] using hσ_tend.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlo hσ_tend
      (fun n ↦ (hr_gt n).le)
      (fun n ↦ convInt1D_le_signedConvMaximal hφ_nn hφ_int hf_meas hf_ae_bdd (hr_pos n) (x n))
  refine hL_le_l.trans ?_
  by_cases hr0 : Tendsto r atTop (𝓝 0)
  · exact le_signedConvMaximal_zero_of_tendsto_zero hφ_nn hφ_int hf_bv hjump hf_bdd
      hx_neg hx_tend hr_pos hr0 hconv_l
  · exact le_signedConvMaximal_zero_of_not_tendsto_zero hφ_nn hφ_int hf_meas hf_ae_bdd
      hx_tend hr_pos hr0 hconv_l

/-- Core theorem at `z = 0` for a globally `BoundedVariationOn` function `f : ℝ → ℝ` (arbitrary
jump sign, reduced to the nonnegative jump case via reflection). -/
private lemma signedConvMaximal_zero_eq_liminf_punctured_of_bv {φ f : ℝ → ℝ}
    (hφ_nn : ∀ y, 0 ≤ φ y) (hφ_int : Integrable φ volume)
    (hf_bv : BoundedVariationOn f univ) :
    signedConvMaximal volume φ f 0 = Filter.liminf (signedConvMaximal volume φ f) (𝓝[≠] 0) := by
  rcases le_total (Function.leftLim f 0) (Function.rightLim f 0) with hle | hge
  · exact signedConvMaximal_zero_eq_liminf_punctured_of_bv_nonneg_jump hφ_nn hφ_int hf_bv hle
  · let φ' : ℝ → ℝ := fun z ↦ φ (-z)
    let f' : ℝ → ℝ := fun y ↦ f (-y)
    have hφ'_nn : ∀ y, 0 ≤ φ' y := fun y ↦ hφ_nn (-y)
    have hφ'_int : Integrable φ' volume := hφ_int.comp_neg
    have hf'_bv : BoundedVariationOn f' univ := by
      have hvar : eVariationOn f' univ = eVariationOn f univ := by
        have hcomp := eVariationOn.comp_eq_of_antitoneOn f (fun y : ℝ ↦ -y) (t := univ)
          (fun _ _ _ _ h ↦ neg_le_neg h)
        have himg : (fun y : ℝ ↦ -y) '' univ = univ := by
          ext y; exact ⟨fun _ ↦ mem_univ y, fun _ ↦ ⟨-y, mem_univ _, neg_neg y⟩⟩
        rw [himg] at hcomp
        exact hcomp
      rw [BoundedVariationOn, hvar]
      exact hf_bv
    have hneg_0 : Tendsto (fun y : ℝ ↦ -y) (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)) := by
      simpa only [neg_zero] using (continuous_neg.continuousAt (x := (0 : ℝ))).tendsto
    have hneg_lt : Tendsto (fun y : ℝ ↦ -y) (𝓝[<] 0) (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (hneg_0.mono_left nhdsWithin_le_nhds)
        (by filter_upwards [self_mem_nhdsWithin] with y (hy : y < 0); exact neg_pos.mpr hy)
    have hneg_gt : Tendsto (fun y : ℝ ↦ -y) (𝓝[>] 0) (𝓝[<] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (hneg_0.mono_left nhdsWithin_le_nhds)
        (by filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y); exact neg_lt_zero.mpr hy)
    have hL' : Function.leftLim f' 0 = Function.rightLim f 0 :=
      leftLim_eq_of_tendsto (f := f') ((hf_bv.tendsto_rightLim 0).comp hneg_lt)
    have hR' : Function.rightLim f' 0 = Function.leftLim f 0 :=
      rightLim_eq_of_tendsto (f := f') ((hf_bv.tendsto_leftLim 0).comp hneg_gt)
    have hjump' : Function.leftLim f' 0 ≤ Function.rightLim f' 0 := by rwa [hL', hR']
    have hres := signedConvMaximal_zero_eq_liminf_punctured_of_bv_nonneg_jump hφ'_nn hφ'_int
      hf'_bv hjump'
    have heq_fun : signedConvMaximal volume φ' f' = fun x ↦ signedConvMaximal volume φ f (-x) :=
      funext (signedConvMaximal_comp_neg φ f)
    rw [heq_fun] at hres
    dsimp only at hres
    rw [neg_zero] at hres
    rw [hres]
    have hmap : Filter.map (fun x : ℝ ↦ -x) (𝓝[≠] (0 : ℝ)) = 𝓝[≠] (0 : ℝ) := by
      have h1 := (Homeomorph.neg ℝ).isOpenEmbedding.map_nhdsWithin_eq ({0}ᶜ : Set ℝ) 0
      have hcoe : (⇑(Homeomorph.neg ℝ) : ℝ → ℝ) = fun x ↦ -x := rfl
      have himg : (fun x : ℝ ↦ -x) '' ({0}ᶜ : Set ℝ) = ({0}ᶜ : Set ℝ) := by
        ext y; simp only [mem_image, mem_compl_iff, mem_singleton_iff]
        exact ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ neg_ne_zero.mpr hx,
          fun hy ↦ ⟨-y, neg_ne_zero.mpr hy, neg_neg y⟩⟩
      rw [hcoe] at h1
      dsimp only at h1
      rw [neg_zero, himg] at h1
      exact h1
    change Filter.liminf (signedConvMaximal volume φ f ∘ fun x : ℝ ↦ -x) (𝓝[≠] 0) = _
    rw [Filter.liminf_comp, hmap]

/-- **Punctured lower-limit property of 1D signed convolution maximal functions**: for every
nonnegative integrable kernel `φ : ℝ → ℝ` and every locally integrable function `f : ℝ → ℝ` with
finite whole-line distributional total variation, at every `z : ℝ` one has
`signedConvMaximal volume φ f z = Filter.liminf (signedConvMaximal volume φ f) (𝓝[≠] z)`. -/
theorem signedConvMaximal_eq_liminf_punctured {φ f : ℝ → ℝ} (hφ_nn : ∀ y, 0 ≤ φ y)
    (hφ_int : Integrable φ volume) (hf_loc : LocallyIntegrable f volume)
    (hf_var : TauCeti.totalVariationOn volume ⊤ f ≠ ⊤) (z : ℝ) :
    signedConvMaximal volume φ f z = Filter.liminf (signedConvMaximal volume φ f) (𝓝[≠] z) := by
  obtain ⟨g, hg_ae, hg_bv, -⟩ := exists_boundedVariationOn_ae_eq_of_totalVariationOn_ne_top
    hf_loc hf_var
  have hcongr : signedConvMaximal volume φ f = signedConvMaximal volume φ g := by
    ext x
    simp only [signedConvMaximal_def, eSignedConvMaximal_congr_ae hg_ae.symm]
  rw [hcongr]
  let g_z : ℝ → ℝ := fun y ↦ g (y + z)
  have hgz_bv : BoundedVariationOn g_z univ := by
    have hvar : eVariationOn g_z univ = eVariationOn g univ := by
      have hcomp := eVariationOn.comp_eq_of_monotoneOn g (fun y : ℝ ↦ y + z) (t := univ)
        (fun _ _ _ _ h ↦ add_le_add_left h z)
      have himg : (fun y : ℝ ↦ y + z) '' univ = univ := by
        ext y; exact ⟨fun _ ↦ mem_univ y, fun _ ↦ ⟨y - z, mem_univ _, sub_add_cancel y z⟩⟩
      rw [himg] at hcomp
      exact hcomp
    rw [BoundedVariationOn, hvar]
    exact hg_bv
  have h0 := signedConvMaximal_zero_eq_liminf_punctured_of_bv hφ_nn hφ_int hgz_bv
  have hshift : signedConvMaximal volume φ g_z = fun x ↦ signedConvMaximal volume φ g (x + z) :=
    funext (signedConvMaximal_comp_add_right φ g z)
  rw [hshift] at h0
  dsimp only at h0
  rw [zero_add] at h0
  rw [h0]
  have hmap : Filter.map (fun x : ℝ ↦ x + z) (𝓝[≠] (0 : ℝ)) = 𝓝[≠] z := by
    have h1 := (Homeomorph.addRight z).isOpenEmbedding.map_nhdsWithin_eq ({0}ᶜ : Set ℝ) 0
    have hcoe : (⇑(Homeomorph.addRight z) : ℝ → ℝ) = fun x ↦ x + z := rfl
    have himg : (fun x : ℝ ↦ x + z) '' ({0}ᶜ : Set ℝ) = ({z}ᶜ : Set ℝ) := by
      ext y; simp only [mem_image, mem_compl_iff, mem_singleton_iff]
      exact ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ fun h ↦ hx (by linarith),
        fun hy ↦ ⟨y - z, sub_ne_zero.mpr hy, sub_add_cancel y z⟩⟩
    rw [hcoe] at h1
    dsimp only at h1
    rw [zero_add, himg] at h1
    exact h1
  change Filter.liminf (signedConvMaximal volume φ g ∘ fun x : ℝ ↦ x + z) (𝓝[≠] 0) = _
  rw [Filter.liminf_comp, hmap]

/-- **Punctured lower-limit property of 1D unsigned convolution maximal functions**: for every
nonnegative integrable kernel `φ : ℝ → ℝ` and every locally integrable function `f : ℝ → ℝ` with
finite whole-line distributional total variation, at every `z : ℝ` one has
`convMaximal volume φ f z = Filter.liminf (convMaximal volume φ f) (𝓝[≠] z)`. -/
theorem convMaximal_eq_liminf_punctured {φ f : ℝ → ℝ} (hφ_nn : ∀ y, 0 ≤ φ y)
    (hφ_int : Integrable φ volume) (hf_loc : LocallyIntegrable f volume)
    (hf_var : TauCeti.totalVariationOn volume ⊤ f ≠ ⊤) (z : ℝ) :
    convMaximal volume φ f z = Filter.liminf (convMaximal volume φ f) (𝓝[≠] z) := by
  obtain ⟨g, hg_ae, hg_bv, -⟩ := exists_boundedVariationOn_ae_eq_of_totalVariationOn_ne_top
    hf_loc hf_var
  have habs_bv : BoundedVariationOn (fun y ↦ |g y|) univ := by
    have hle : eVariationOn (fun y ↦ |g y|) univ ≤ eVariationOn g univ := by
      rw [eVariationOn]
      refine iSup_le fun ⟨n, u, hu, _⟩ ↦ ?_
      refine le_trans (Finset.sum_le_sum fun i _ ↦ ?_)
        (eVariationOn.sum_le hu fun _ ↦ mem_univ _)
      simp only [edist_dist, Real.dist_eq]
      exact ENNReal.ofReal_le_ofReal (abs_abs_sub_abs_le_abs_sub _ _)
    exact ne_top_of_le_ne_top hg_bv hle
  obtain ⟨M, _, hg_bdd⟩ : ∃ M ≥ 0, ∀ y : ℝ, |g y| ≤ M := by
    have hfin : eVariationOn g univ ≠ ⊤ := hg_bv
    refine ⟨|g 0| + (eVariationOn g univ).toReal, add_nonneg (abs_nonneg _) ENNReal.toReal_nonneg,
      fun y ↦ ?_⟩
    have hdist : dist (g y) (g 0) ≤ (eVariationOn g univ).toReal := by
      have h1 := eVariationOn.edist_le g (mem_univ y) (mem_univ 0)
      rw [edist_dist] at h1
      exact (ENNReal.ofReal_le_iff_le_toReal hfin).mp h1
    rw [Real.dist_eq] at hdist
    linarith [abs_sub_abs_le_abs_sub (g y) (g 0)]
  have hfun_eq : convMaximal volume φ f = signedConvMaximal volume φ (fun y ↦ |g y|) := by
    ext x
    rw [convMaximal_congr_ae (hg_ae.symm.mono fun _ hy ↦ by rw [hy]),
      ← convMaximal_abs volume φ g x]
    exact convMaximal_eq_signedConvMaximal hφ_nn hφ_int
      habs_bv.stronglyMeasurable.aestronglyMeasurable
      (.of_forall fun _ ↦ abs_nonneg _)
      (.of_forall fun y ↦ by simpa [Real.norm_eq_abs, abs_abs] using hg_bdd y) x
  rw [hfun_eq]
  exact signedConvMaximal_eq_liminf_punctured hφ_nn hφ_int
    (habs_bv.memLp_top.locallyIntegrable le_top)
    (habs_bv.totalVariationOn_lt_top ⊤).ne z

/-! ### Part 4: Agreement of classical and distributional variation for 1D convolution maximal
functions -/

/-- If `φ ≥ 0` is integrable, `f` is locally integrable with finite whole-line distributional total
variation, and `signedConvMaximal volume φ f` has finite classical pointwise variation, then
`signedConvMaximal volume φ f` coincides with its lower-limit representative and its classical
variation equals its whole-line distributional total variation. -/
theorem eVariationOn_signedConvMaximal_eq_totalVariationOn_of_ne_top {φ f : ℝ → ℝ}
    (hφ_nn : ∀ y, 0 ≤ φ y) (hφ_int : Integrable φ volume) (hf_loc : LocallyIntegrable f volume)
    (hf_var : TauCeti.totalVariationOn volume ⊤ f ≠ ⊤)
    (hm_bv : BoundedVariationOn (signedConvMaximal volume φ f) univ) :
    eVariationOn (signedConvMaximal volume φ f) univ =
      TauCeti.totalVariationOn volume ⊤ (signedConvMaximal volume φ f) :=
  eVariationOn_eq_totalVariationOn_of_eq_liminf_punctured hm_bv
    (signedConvMaximal_eq_liminf_punctured hφ_nn hφ_int hf_loc hf_var)

/-- If `φ ≥ 0` is integrable, `f` is locally integrable with finite whole-line distributional total
variation, and `convMaximal volume φ f` has finite classical pointwise variation, then
`convMaximal volume φ f` coincides with its lower-limit representative and its classical variation
equals its whole-line distributional total variation. -/
theorem eVariationOn_convMaximal_eq_totalVariationOn_of_ne_top {φ f : ℝ → ℝ}
    (hφ_nn : ∀ y, 0 ≤ φ y) (hφ_int : Integrable φ volume) (hf_loc : LocallyIntegrable f volume)
    (hf_var : TauCeti.totalVariationOn volume ⊤ f ≠ ⊤)
    (hm_bv : BoundedVariationOn (convMaximal volume φ f) univ) :
    eVariationOn (convMaximal volume φ f) univ =
      TauCeti.totalVariationOn volume ⊤ (convMaximal volume φ f) :=
  eVariationOn_eq_totalVariationOn_of_eq_liminf_punctured hm_bv
    (convMaximal_eq_liminf_punctured hφ_nn hφ_int hf_loc hf_var)

end PuncturedLiminf

end PaperLib.MeasureTheory
